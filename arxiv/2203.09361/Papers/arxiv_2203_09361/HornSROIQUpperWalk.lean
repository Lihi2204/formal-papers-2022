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

public import Papers.arxiv_2203_09361.HornSROIQUpperWalkBase

/-!
# Bit-Vector NFA Walk Summaries (Part 2: `rootToSubB` and `rootToRootB`)

Proves exact soundness and completeness for `rootToSubB` and `rootToRootB`.
-/

public section

namespace Papers.arxiv_2203_09361

theorem rootToSubB_iff {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    {A : RoleNFA} (hAWF : A.WellFormed) :
    let U := satU OList.length T'.concepts.length P
    let st := satClosureB T' s OList P
    let roots := canonRootsB U st
    let M := numMS roots.length (satTwoM T'.concepts.length P) (satTwoN T'.roles.length P)
    let dl := downLoopB T' OList.length P (satInvTbl T') st roots A
    let r2s := rootToSubB T' OList.length P (satInvTbl T') st roots A dl
    ∀ (r₁ : ℕ) (hr₁ : r₁ < roots.length), ∀ p₁ < A.numStates, ∀ idx < M, ∀ p₂ < A.numStates,
      r2s.getD (((r₁ * A.numStates + p₁) * M + idx) * A.numStates + p₂) false = true ↔
        RootToSub T' s OList.toFinset A
          (decodeRoot hwf hnodup hsO hnomO hPm hPn r₁ hr₁) p₁
          (decodeMS hwf hnodup hsO hnomO hPm hPn idx) p₂ := by
  intro U st roots M dl r2s
  let q := A.numStates; let numR := roots.length; let V := numR * q * M * q
  have hdl_iff := downLoopB_iff hwf hnodup hsO hnomO hPm hPn hAWF
  have htwoM : satTwoM T'.concepts.length P = 2 ^ T'.concepts.length := min_eq_right hPm
  have hMpos : 0 < satTwoM T'.concepts.length P := by
    rw [htwoM]; exact Nat.pos_of_ne_zero (by positivity)
  have hsound : ∀ code < V, r2s.getD code false = true →
      ∀ (hr₁ : ((code / q) / M) / q < numR),
        RootToSub T' s OList.toFinset A
          (decodeRoot hwf hnodup hsO hnomO hPm hPn (((code / q) / M) / q) hr₁)
          (((code / q) / M) % q)
          (decodeMS hwf hnodup hsO hnomO hPm hPn ((code / q) % M)) (code % q) := by
    refine boolFixpoint_sound (V := V) (P := fun code =>
      ∀ (hr₁ : ((code / q) / M) / q < numR),
        RootToSub T' s OList.toFinset A
          (decodeRoot hwf hnodup hsO hnomO hPm hPn (((code / q) / M) / q) hr₁)
          (((code / q) / M) % q)
          (decodeMS hwf hnodup hsO hnomO hPm hPn ((code / q) % M)) (code % q)) ?_
    intro cur _hlen hcur code hcode hstep hr₁
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hcode, Option.map_some,
      Option.getD_some] at hstep
    have hqpos : 0 < q := by
      by_contra h0; have : q = 0 := by omega
      simp [V, this] at hcode
    have hMgt : 0 < M := by
      by_contra h0; have : M = 0 := by omega
      simp [V, this] at hcode
    have hp2 : code % q < q := Nat.mod_lt _ hqpos
    have hidx : (code / q) % M < M := Nat.mod_lt _ hMgt
    have hp1 : ((code / q) / M) % q < q := Nat.mod_lt _ hqpos
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.any_eq_true, List.mem_range, List.contains_eq_mem] at hstep
    rcases hstep with ((⟨heq, hdl1⟩ | ⟨p', hp', heps, hrec⟩) | ⟨hge, p', hp', hjmp, hdl1⟩) |
        ⟨idx₂, h2M, hmst, q₂, hq2, hrec, p', hp', hup, hdl1⟩
    · have hdl' := (hdl_iff _ hidx _ hp1 _ hp2).mp hdl1
      have hdec : decodeMS hwf hnodup hsO hnomO hPm hPn ((code / q) % M) =
          .root (decodeRoot hwf hnodup hsO hnomO hPm hPn (((code / q) / M) / q) hr₁) := by
        dsimp only [decodeMS_def]
        have hlt' : (code / q) % M < numR := heq ▸ hr₁
        dsimp only [q, M, numR, roots, U, st] at hlt' ⊢
        simp only [hlt', ↓reduceDIte, MState.root.injEq]
        congr 1
      rw [hdec] at hdl' ⊢
      exact RootToSub.root_self hdl'
    · have hrec_lt := quad_lt hr₁ hp' hidx hp2
      have d := div_mod_quad hp' hidx hp2 (a := ((code / q) / M) / q)
      dsimp only [q, M, numR] at d
      have hr2s' := hcur _ hrec_lt hrec (by dsimp only [q, M, numR]; rw [d.2.2.2]; exact hr₁)
      dsimp only [q, M, numR] at hr2s'
      simp only [d.1, d.2.1, d.2.2.1, d.2.2.2] at hr2s'
      exact RootToSub.eps_l heps hr2s'
    · have hdl' := (hdl_iff _ hidx _ hp' _ hp2).mp hdl1
      have hnotlt : ¬ ((code / q) % M < numR) := by dsimp only [q, M, numR]; omega
      obtain ⟨_, _, hdec⟩ : ∃ p R, decodeMS hwf hnodup hsO hnomO hPm hPn ((code / q) % M) =
          .anon p R (maskToFinset T'.concepts.length
            (msYMask numR (satTwoM T'.concepts.length P) ((code / q) % M))) :=
        ⟨_, _, by dsimp only [decodeMS_def]; dsimp only [q, M, numR, roots, U, st] at hnotlt ⊢
                  simp only [hnotlt, ↓reduceDIte]; rfl⟩
      have hYlt : msYMask numR (satTwoM T'.concepts.length P) ((code / q) % M) <
          2 ^ T'.concepts.length := lt_of_lt_of_eq (Nat.mod_lt _ hMpos) htwoM
      have hje := (edgeNamedToAnonB_iff hwf hnodup hsO hnomO hPm hPn A hr₁ hYlt).mp hjmp
      rw [hdec] at hdl' ⊢
      exact RootToSub.direct_jump hje hdl'
    · have hdl' := (hdl_iff _ hidx _ hp' _ hp2).mp hdl1
      have hmstep := mStepB_sound hwf hnodup hsO hnomO hPm hPn hidx h2M hmst
      have h2ge : ¬ (idx₂ < numR) := mStepB_target_ge hmst
      obtain ⟨_, hdec2⟩ : ∃ p, decodeMS hwf hnodup hsO hnomO hPm hPn idx₂ =
          .anon p (maskToFinset T'.roles.length
            (msRMask numR (satTwoM T'.concepts.length P) (satTwoN T'.roles.length P) idx₂))
            (maskToFinset T'.concepts.length
              (msYMask numR (satTwoM T'.concepts.length P) idx₂)) :=
        ⟨_, by dsimp only [decodeMS_def]; dsimp only [numR, roots, U, st] at h2ge
               simp only [h2ge, ↓reduceDIte]; rfl⟩
      have hrec_lt := quad_lt hr₁ hp1 h2M hq2
      have d := div_mod_quad hp1 h2M hq2 (a := ((code / q) / M) / q)
      dsimp only [q, M, numR] at d
      have hr2s' := hcur _ hrec_lt hrec (by dsimp only [q, M, numR]; rw [d.2.2.2]; exact hr₁)
      dsimp only [q, M, numR] at hr2s'
      simp only [d.1, d.2.1, d.2.2.1, d.2.2.2, hdec2] at hr2s'
      rw [hdec2] at hmstep
      exact RootToSub.via_child hmstep hr2s' ((edgeUpB_iff _ _ _ _ _).mp hup) hdl'
  have hcomp : ∀ q₁ p₁ ms p₂, RootToSub T' s OList.toFinset A q₁ p₁ ms p₂ →
      ∀ (r₁ : ℕ) (hr₁ : r₁ < numR),
        decodeRoot hwf hnodup hsO hnomO hPm hPn r₁ hr₁ = q₁ →
      ∀ idx < M, decodeMS hwf hnodup hsO hnomO hPm hPn idx = ms →
        r2s.getD (((r₁ * q + p₁) * M + idx) * q + p₂) false = true := by
    intro q₁ p₁ ms p₂ hrs
    induction hrs with
    | root_self hdl1 =>
      intro r₁ hr₁ hdecR idx hidx hdec
      have hp1 := hdl1.start_lt hAWF; have hp2 := hdl1.end_lt hAWF
      have hidx_eq : idx = r₁ := by
        dsimp only [decodeMS_def] at hdec
        split_ifs at hdec with hlt
        exact decodeRoot_injective hwf hnodup hsO hnomO hPm hPn hlt hr₁
          (MState.root.inj hdec |>.trans hdecR.symm)
      have hc := quad_lt hr₁ hp1 hidx hp2
      have d := div_mod_quad hp1 hidx hp2 (a := r₁)
      dsimp only [q, numR, M] at d
      apply boolFixpoint_closed hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
        Option.getD_some]
      dsimp only [q, numR, M]
      rw [d.1, d.2.1, d.2.2.1, d.2.2.2]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact Or.inl (Or.inl (Or.inl
        ⟨hidx_eq, (hdl_iff idx hidx _ hp1 _ hp2).mpr (hdec.symm ▸ hdl1)⟩))
    | eps_l heps hrest ih =>
      intro r₁ hr₁ hdecR idx hidx hdec
      have hp1 := (hAWF.2 _ heps).1; have hp' := (hAWF.2 _ heps).2
      have hlt_e : ∀ q₁ p₁ ms p₂, RootToSub T' s OList.toFinset A q₁ p₁ ms p₂ → p₂ < q := by
        intro _ _ _ _ h; induction h with
        | root_self hdl => exact hdl.end_lt hAWF
        | eps_l _ _ ih' => exact ih'
        | direct_jump _ hdl => exact hdl.end_lt hAWF
        | via_child _ _ _ hdl _ => exact hdl.end_lt hAWF
      have hp2 := hlt_e _ _ _ _ hrest
      have hc := quad_lt hr₁ hp1 hidx hp2
      have d := div_mod_quad hp1 hidx hp2 (a := r₁)
      dsimp only [q, numR, M] at d
      apply boolFixpoint_closed hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
        Option.getD_some]
      dsimp only [q, numR, M]
      rw [d.1, d.2.1, d.2.2.1, d.2.2.2]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        List.contains_eq_mem, decide_eq_true_eq]
      exact Or.inl (Or.inl (Or.inr ⟨_, hp', heps, ih r₁ hr₁ hdecR idx hidx hdec⟩))
    | direct_jump hjmp hdl1 =>
      intro r₁ hr₁ hdecR idx hidx hdec
      have ⟨_, _, hre, _, _⟩ := hjmp
      have hp1 := (hAWF.2 _ hre).1; have hp' := hdl1.start_lt hAWF; have hp2 := hdl1.end_lt hAWF
      have hge : numR ≤ idx := by
        by_contra hlt; push Not at hlt
        dsimp only [decodeMS_def] at hdec; dsimp only [numR, roots, U,
          st] at hlt
        simp only [hlt, ↓reduceDIte] at hdec; cases hdec
      have hnotlt : ¬ (idx < numR) := by omega
      have hdec' := hdec
      dsimp only [decodeMS_def] at hdec'; dsimp only [numR, roots, U,
        st] at hnotlt
      simp only [hnotlt, ↓reduceDIte, MState.anon.injEq] at hdec'
      have hY_eq := hdec'.2.2
      have hYlt : msYMask numR (satTwoM T'.concepts.length P) idx < 2 ^ T'.concepts.length :=
        lt_of_lt_of_eq (Nat.mod_lt _ hMpos) htwoM
      have hc := quad_lt hr₁ hp1 hidx hp2
      have d := div_mod_quad hp1 hidx hp2 (a := r₁)
      dsimp only [q, numR, M] at d
      apply boolFixpoint_closed hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
        Option.getD_some]
      dsimp only [q, numR, M]
      rw [d.1, d.2.1, d.2.2.1, d.2.2.2]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.mem_range]
      exact Or.inl (Or.inr ⟨hge, _, hp',
        (edgeNamedToAnonB_iff hwf hnodup hsO hnomO hPm hPn A hr₁ hYlt).mpr
          (by rw [hdecR, hY_eq]; exact hjmp),
        (hdl_iff idx hidx _ hp' _ hp2).mpr (hdec.symm ▸ hdl1)⟩)
    | via_child hmstep hrest hup hdl1 ih =>
      intro r₁ hr₁ hdecR idx hidx hdec
      have hlt_s : ∀ q₁ p₁ ms p₂, RootToSub T' s OList.toFinset A q₁ p₁ ms p₂ → p₁ < q := by
        intro _ _ _ _ h; induction h with
        | root_self hdl => exact hdl.start_lt hAWF
        | eps_l he _ _ => exact (hAWF.2 _ he).1
        | direct_jump hj _ => obtain ⟨_, _, he, _, _⟩ := hj; exact (hAWF.2 _ he).1
        | via_child _ _ _ _ ih' => exact ih'
      have hp1 := hlt_s _ _ _ _ hrest
      have ⟨_, _, heu, _, _⟩ := hup
      have hq2 := (hAWF.2 _ heu).1; have hp' := hdl1.start_lt hAWF; have hp2 := hdl1.end_lt hAWF
      rw [← hdec] at hmstep
      obtain ⟨idx₂, h2M, hdec2, hmst⟩ := mStepB_complete hwf hnodup hsO hnomO hPm hPn hidx hmstep
      have h2ge : ¬ (idx₂ < numR) := mStepB_target_ge hmst
      have hdec2' := hdec2
      dsimp only [decodeMS_def] at hdec2'; dsimp only [numR, roots, U,
        st] at h2ge
      simp only [h2ge, ↓reduceDIte, MState.anon.injEq] at hdec2'
      have hR_eq := hdec2'.2.1
      have hc := quad_lt hr₁ hp1 hidx hp2
      have d := div_mod_quad hp1 hidx hp2 (a := r₁)
      dsimp only [q, numR, M] at d
      apply boolFixpoint_closed hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
        Option.getD_some]
      dsimp only [q, numR, M]
      rw [d.1, d.2.1, d.2.2.1, d.2.2.2]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
      exact Or.inr ⟨idx₂, h2M, hmst, _, hq2, ih r₁ hr₁ hdecR idx₂ h2M hdec2, _, hp',
        (edgeUpB_iff _ _ _ _ _).mpr (hR_eq.symm ▸ hup),
        (hdl_iff idx hidx _ hp' _ hp2).mpr (hdec.symm ▸ hdl1)⟩
  intro r₁ hr₁ p₁ hp1 idx hidx p₂ hp2
  constructor
  · intro h
    have hc := quad_lt hr₁ hp1 hidx hp2
    have d := div_mod_quad hp1 hidx hp2 (a := r₁)
    dsimp only [q, numR, M] at d
    have h1 := hsound _ hc h (by dsimp only [q, numR, M]; rw [d.2.2.2]; exact hr₁)
    dsimp only [q, numR, M] at h1
    simpa only [d.1, d.2.1, d.2.2.1, d.2.2.2] using h1
  · exact fun h => hcomp _ _ _ _ h r₁ hr₁ rfl idx hidx rfl

theorem rootToRootB_iff {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    {A : RoleNFA} (hAWF : A.WellFormed) :
    let U := satU OList.length T'.concepts.length P
    let st := satClosureB T' s OList P
    let roots := canonRootsB U st
    let dl := downLoopB T' OList.length P (satInvTbl T') st roots A
    let s2r := subToRootB T' OList.length P (satInvTbl T') st roots A dl
    let r2s := rootToSubB T' OList.length P (satInvTbl T') st roots A dl
    let reach := reachMSB T' OList.length P (satInvTbl T') st roots
    let r2r := rootToRootB T' OList.length P (satInvTbl T') st roots A dl s2r r2s reach
    ∀ (r₁ : ℕ) (hr₁ : r₁ < roots.length), ∀ p₁ < A.numStates,
      ∀ (r₂ : ℕ) (hr₂ : r₂ < roots.length), ∀ p₂ < A.numStates,
      r2r.getD (((r₁ * A.numStates + p₁) * roots.length + r₂) * A.numStates + p₂) false = true ↔
        RootToRoot T' s OList.toFinset A
          (decodeRoot hwf hnodup hsO hnomO hPm hPn r₁ hr₁) p₁
          (decodeRoot hwf hnodup hsO hnomO hPm hPn r₂ hr₂) p₂ := by
  intro U st roots dl s2r r2s reach r2r
  let q := A.numStates; let numR := roots.length
  let M := numMS numR (satTwoM T'.concepts.length P) (satTwoN T'.roles.length P)
  let V := numR * q * numR * q
  have hdl_iff := downLoopB_iff hwf hnodup hsO hnomO hPm hPn hAWF
  have hs2r_iff := subToRootB_iff hwf hnodup hsO hnomO hPm hPn hAWF
  have hr2s_iff := rootToSubB_iff hwf hnodup hsO hnomO hPm hPn hAWF
  have hreach_s := reachMSB_sound hwf hnodup hsO hnomO hPm hPn
  have hsound : ∀ code < V, r2r.getD code false = true →
      ∀ (hr₁ : ((code / q) / numR) / q < numR) (hr₂ : (code / q) % numR < numR),
        RootToRoot T' s OList.toFinset A
          (decodeRoot hwf hnodup hsO hnomO hPm hPn (((code / q) / numR) / q) hr₁)
          (((code / q) / numR) % q)
          (decodeRoot hwf hnodup hsO hnomO hPm hPn ((code / q) % numR) hr₂) (code % q) := by
    refine boolFixpoint_sound (V := V) (P := fun code =>
      ∀ (hr₁ : ((code / q) / numR) / q < numR) (hr₂ : (code / q) % numR < numR),
        RootToRoot T' s OList.toFinset A
          (decodeRoot hwf hnodup hsO hnomO hPm hPn (((code / q) / numR) / q) hr₁)
          (((code / q) / numR) % q)
          (decodeRoot hwf hnodup hsO hnomO hPm hPn ((code / q) % numR) hr₂) (code % q)) ?_
    intro cur _hlen hcur code hcode hstep hr₁ hr₂
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hcode, Option.map_some,
      Option.getD_some] at hstep
    have hqpos : 0 < q := by
      by_contra h0; have : q = 0 := by omega
      simp [V, this] at hcode
    have hp2 : code % q < q := Nat.mod_lt _ hqpos
    have hp1 : ((code / q) / numR) % q < q := Nat.mod_lt _ hqpos
    have hr1M : ((code / q) / numR) / q < M := by dsimp only [M, numMS_def]; omega
    have hr2M : (code / q) % numR < M := by dsimp only [M, numMS_def]; omega
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
      List.mem_range] at hstep
    rcases hstep with ((((⟨heq, hdl1⟩ | hne) | ⟨i2, hi2, hmst, q', hq', hdn, hs2⟩) |
        ⟨i2, hi2, hmst, q', hq', hr2, hup⟩) | ⟨idx, hidx, hrch, p', hp', hr2, hs2⟩) |
        ⟨r', hr', p', hp', hc1, hc2⟩
    · have hdl' := (hdl_iff _ hr1M _ hp1 _ hp2).mp hdl1
      have hdec1 : decodeMS hwf hnodup hsO hnomO hPm hPn (((code / q) / numR) / q) =
          .root (decodeRoot hwf hnodup hsO hnomO hPm hPn (((code / q) / numR) / q) hr₁) := by
        dsimp only [decodeMS_def]; dsimp only [q, numR, roots, U, st] at hr₁ ⊢
        simp only [hr₁, ↓reduceDIte]
      rw [hdec1] at hdl'
      have hqeq : decodeRoot hwf hnodup hsO hnomO hPm hPn ((code / q) % numR) hr₂ =
          decodeRoot hwf hnodup hsO hnomO hPm hPn (((code / q) / numR) / q) hr₁ := by
        congr 1; exact heq.symm
      rw [hqeq]; exact RootToRoot.down hdl'
    · obtain ⟨r, jr, hre, hr, hrol⟩ :=
        (edgeNamedB_iff hwf hnodup hsO hnomO hPm hPn A
          (canonRootsB_getD_lt hr₁) (canonRootsB_getD_lt hr₂)).mp hne
      exact RootToRoot.named_edge ⟨r, jr, hre, hr,
        satFact_rol_nodeEq_r
          (satFact_rol_nodeEq_l hrol (decodeRoot_rep_nodeEq hwf hnodup hsO hnomO hPm hPn hr₁))
          (decodeRoot_rep_nodeEq hwf hnodup hsO hnomO hPm hPn hr₂)⟩
    · have hmstep := mStepB_sound hwf hnodup hsO hnomO hPm hPn hr1M hi2 hmst
      have h2ge : ¬ (i2 < numR) := mStepB_target_ge hmst
      have hdec1 : decodeMS hwf hnodup hsO hnomO hPm hPn (((code / q) / numR) / q) =
          .root (decodeRoot hwf hnodup hsO hnomO hPm hPn (((code / q) / numR) / q) hr₁) := by
        dsimp only [decodeMS_def]; dsimp only [q, numR, roots, U, st] at hr₁ ⊢
        simp only [hr₁, ↓reduceDIte]
      obtain ⟨_, hdec2⟩ : ∃ p, decodeMS hwf hnodup hsO hnomO hPm hPn i2 =
          .anon p (maskToFinset T'.roles.length
            (msRMask numR (satTwoM T'.concepts.length P) (satTwoN T'.roles.length P) i2))
            (maskToFinset T'.concepts.length
              (msYMask numR (satTwoM T'.concepts.length P) i2)) :=
        ⟨_, by dsimp only [decodeMS_def]; dsimp only [numR, roots, U, st] at h2ge
               simp only [h2ge, ↓reduceDIte]; rfl⟩
      have hs2' := (hs2r_iff i2 hi2 q' hq' ((code / q) % numR) hr₂ (code % q) hp2).mp hs2
      rw [hdec1, hdec2] at hmstep; rw [hdec2] at hs2'
      exact RootToRoot.via_child hmstep ((edgeDownB_iff _ _ _ _ _).mp hdn) hs2'
    · have hmstep := mStepB_sound hwf hnodup hsO hnomO hPm hPn hr2M hi2 hmst
      have h2ge : ¬ (i2 < numR) := mStepB_target_ge hmst
      have hdec2r : decodeMS hwf hnodup hsO hnomO hPm hPn ((code / q) % numR) =
          .root (decodeRoot hwf hnodup hsO hnomO hPm hPn ((code / q) % numR) hr₂) := by
        dsimp only [decodeMS_def]; dsimp only [q, numR, roots, U, st] at hr₂ ⊢
        simp only [hr₂, ↓reduceDIte]
      obtain ⟨_, hdec2⟩ : ∃ p, decodeMS hwf hnodup hsO hnomO hPm hPn i2 =
          .anon p (maskToFinset T'.roles.length
            (msRMask numR (satTwoM T'.concepts.length P) (satTwoN T'.roles.length P) i2))
            (maskToFinset T'.concepts.length
              (msYMask numR (satTwoM T'.concepts.length P) i2)) :=
        ⟨_, by dsimp only [decodeMS_def]; dsimp only [numR, roots, U, st] at h2ge
               simp only [h2ge, ↓reduceDIte]; rfl⟩
      have hr2' := (hr2s_iff _ hr₁ _ hp1 i2 hi2 q' hq').mp hr2
      rw [hdec2r, hdec2] at hmstep; rw [hdec2] at hr2'
      exact RootToRoot.via_jump_up hmstep hr2' ((edgeUpB_iff _ _ _ _ _).mp hup)
    · exact RootToRoot.via_jump_jump (hreach_s idx hidx hrch)
        ((hr2s_iff _ hr₁ _ hp1 idx hidx p' hp').mp hr2)
        ((hs2r_iff idx hidx p' hp' _ hr₂ _ hp2).mp hs2)
    · have h1lt := quad_lt hr₁ hp1 hr' hp'
      have h2lt := quad_lt hr' hp' hr₂ hp2
      have d1 := div_mod_quad hp1 hr' hp' (a := ((code / q) / numR) / q)
      have d2 := div_mod_quad hp' hr₂ hp2 (a := r')
      dsimp only [q, numR] at d1 d2
      have rr1 := hcur _ h1lt hc1 (by dsimp only [q, numR]; rw [d1.2.2.2]; exact hr₁)
        (by dsimp only [q, numR]; rw [d1.2.1]; exact hr')
      have rr2 := hcur _ h2lt hc2 (by dsimp only [q, numR]; rw [d2.2.2.2]; exact hr')
        (by dsimp only [q, numR]; rw [d2.2.1]; exact hr₂)
      dsimp only [q, numR] at rr1 rr2
      simp only [d1.1, d1.2.1, d1.2.2.1, d1.2.2.2] at rr1
      simp only [d2.1, d2.2.1, d2.2.2.1, d2.2.2.2] at rr2
      exact RootToRoot.trans rr1 rr2
  have hrr_lt : ∀ q₁ p₁ q₂ p₂, RootToRoot T' s OList.toFinset A q₁ p₁ q₂ p₂ →
      p₁ < q ∧ p₂ < q := by
    have hs2r_lt : ∀ ms p₁ q₂ p₂, SubToRoot T' s OList.toFinset A ms p₁ q₂ p₂ →
        p₁ < q ∧ p₂ < q := by
      intro _ _ _ _ h; induction h with
      | root_self hdl => exact ⟨hdl.start_lt hAWF, hdl.end_lt hAWF⟩
      | direct_jump hdl hj =>
        obtain ⟨_, _, he, _, _⟩ := hj; exact ⟨hdl.start_lt hAWF, (hAWF.2 _ he).2⟩
      | via_child hdl _ _ _ ih => exact ⟨hdl.start_lt hAWF, ih.2⟩
      | eps_r _ he ih => exact ⟨ih.1, (hAWF.2 _ he).2⟩
    have hr2s_lt : ∀ q₁ p₁ ms p₂, RootToSub T' s OList.toFinset A q₁ p₁ ms p₂ →
        p₁ < q ∧ p₂ < q := by
      intro _ _ _ _ h; induction h with
      | root_self hdl => exact ⟨hdl.start_lt hAWF, hdl.end_lt hAWF⟩
      | eps_l he _ ih => exact ⟨(hAWF.2 _ he).1, ih.2⟩
      | direct_jump hj hdl =>
        obtain ⟨_, _, he, _, _⟩ := hj; exact ⟨(hAWF.2 _ he).1, hdl.end_lt hAWF⟩
      | via_child _ _ _ hdl ih => exact ⟨ih.1, hdl.end_lt hAWF⟩
    intro _ _ _ _ h; induction h with
    | down hdl => exact ⟨hdl.start_lt hAWF, hdl.end_lt hAWF⟩
    | named_edge he => obtain ⟨_, _, hre, _, _⟩ := he; exact hAWF.2 _ hre
    | via_child _ hdn hs2 =>
      obtain ⟨_, _, hre, _, _⟩ := hdn; exact ⟨(hAWF.2 _ hre).1, (hs2r_lt _ _ _ _ hs2).2⟩
    | via_jump_up _ hr2 hup =>
      obtain ⟨_, _, hre, _, _⟩ := hup; exact ⟨(hr2s_lt _ _ _ _ hr2).1, (hAWF.2 _ hre).2⟩
    | via_jump_jump _ hr2 hs2 => exact ⟨(hr2s_lt _ _ _ _ hr2).1, (hs2r_lt _ _ _ _ hs2).2⟩
    | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  have hcomp : ∀ q₁ p₁ q₂ p₂, RootToRoot T' s OList.toFinset A q₁ p₁ q₂ p₂ →
      ∀ (r₁ : ℕ) (hr₁ : r₁ < numR), decodeRoot hwf hnodup hsO hnomO hPm hPn r₁ hr₁ = q₁ →
      ∀ (r₂ : ℕ) (hr₂ : r₂ < numR), decodeRoot hwf hnodup hsO hnomO hPm hPn r₂ hr₂ = q₂ →
        r2r.getD (((r₁ * q + p₁) * numR + r₂) * q + p₂) false = true := by
    intro q₁ p₁ q₂ p₂ hrr
    induction hrr with
    | down hdl1 =>
      intro r₁ hr₁ hdec1 r₂ hr₂ hdec2
      have hp1 := hdl1.start_lt hAWF; have hp2 := hdl1.end_lt hAWF
      have heq := decodeRoot_injective hwf hnodup hsO hnomO hPm hPn hr₁ hr₂ (hdec1.trans hdec2.symm)
      have hc := quad_lt hr₁ hp1 hr₂ hp2
      have d := div_mod_quad hp1 hr₂ hp2 (a := r₁)
      dsimp only [q, numR, M] at d
      apply boolFixpoint_closed hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
        Option.getD_some]
      dsimp only [q, numR, M]
      rw [d.1, d.2.1, d.2.2.1, d.2.2.2]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      have hr1M : r₁ < M := by dsimp only [M, numMS_def]; omega
      have hdec_r1 : decodeMS hwf hnodup hsO hnomO hPm hPn r₁ =
          .root (decodeRoot hwf hnodup hsO hnomO hPm hPn r₁ hr₁) := by
        dsimp only [decodeMS_def]; dsimp only [numR, roots, U, st] at hr₁
        simp only [hr₁, ↓reduceDIte]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨heq,
        (hdl_iff r₁ hr1M _ hp1 _ hp2).mpr (by rw [hdec_r1, hdec1]; exact hdl1)⟩))))
    | named_edge hne =>
      intro r₁ hr₁ hdec1 r₂ hr₂ hdec2
      obtain ⟨r, jr, hre, hr, hrol⟩ := hne
      have ⟨hp1, hp2⟩ := hAWF.2 _ hre
      have hc := quad_lt hr₁ hp1 hr₂ hp2
      have d := div_mod_quad hp1 hr₂ hp2 (a := r₁)
      dsimp only [q, numR, M] at d
      apply boolFixpoint_closed hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
        Option.getD_some]
      dsimp only [q, numR, M]
      rw [d.1, d.2.1, d.2.2.1, d.2.2.2]
      simp only [Bool.or_eq_true]
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ((edgeNamedB_iff hwf hnodup hsO hnomO hPm hPn A
          (canonRootsB_getD_lt hr₁) (canonRootsB_getD_lt hr₂)).mpr ?_)))))
      refine ⟨r, jr, hre, hr, ?_⟩
      rw [← hdec1, ← hdec2] at hrol
      exact satFact_rol_nodeEq_r
        (satFact_rol_nodeEq_l hrol
          (nodeEq_symm (decodeRoot_rep_nodeEq hwf hnodup hsO hnomO hPm hPn hr₁)))
        (nodeEq_symm (decodeRoot_rep_nodeEq hwf hnodup hsO hnomO hPm hPn hr₂))
    | via_child hmstep hdn hs2 =>
      intro r₁ hr₁ hdec1 r₂ hr₂ hdec2
      have ⟨_, _, hre, _, _⟩ := hdn
      have hp1 := (hAWF.2 _ hre).1; have hq' := (hAWF.2 _ hre).2
      have hp2 := (hrr_lt _ _ _ _ (RootToRoot.via_child hmstep hdn hs2)).2
      have hr1M : r₁ < M := by dsimp only [M, numMS_def]; omega
      have hdec_r1 : decodeMS hwf hnodup hsO hnomO hPm hPn r₁ =
          .root (decodeRoot hwf hnodup hsO hnomO hPm hPn r₁ hr₁) := by
        dsimp only [decodeMS_def]; dsimp only [numR, roots, U, st] at hr₁
        simp only [hr₁, ↓reduceDIte]
      rw [← hdec1, ← hdec_r1] at hmstep
      obtain ⟨i2, hi2, hdec2m, hmst⟩ := mStepB_complete hwf hnodup hsO hnomO hPm hPn hr1M hmstep
      have h2ge : ¬ (i2 < numR) := mStepB_target_ge hmst
      have hdec2m' := hdec2m
      dsimp only [decodeMS_def] at hdec2m'; dsimp only [numR, roots, U,
        st] at h2ge
      simp only [h2ge, ↓reduceDIte, MState.anon.injEq] at hdec2m'
      have hR_eq := hdec2m'.2.1
      have hc := quad_lt hr₁ hp1 hr₂ hp2
      have d := div_mod_quad hp1 hr₂ hp2 (a := r₁)
      dsimp only [q, numR, M] at d
      apply boolFixpoint_closed hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
        Option.getD_some]
      dsimp only [q, numR, M]
      rw [d.1, d.2.1, d.2.2.1, d.2.2.2]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i2, hi2, hmst, _, hq',
        (edgeDownB_iff _ _ _ _ _).mpr (hR_eq.symm ▸ hdn),
        (hs2r_iff i2 hi2 _ hq' r₂ hr₂ _ hp2).mpr (by rw [hdec2m, hdec2]; exact hs2)⟩)))
    | via_jump_up hmstep hr2 hup =>
      intro r₁ hr₁ hdec1 r₂ hr₂ hdec2
      have ⟨_, _, hre, _, _⟩ := hup
      have hq' := (hAWF.2 _ hre).1; have hp2 := (hAWF.2 _ hre).2
      have hp1 := (hrr_lt _ _ _ _ (RootToRoot.via_jump_up hmstep hr2 hup)).1
      have hr2M : r₂ < M := by dsimp only [M, numMS_def]; omega
      have hdec_r2 : decodeMS hwf hnodup hsO hnomO hPm hPn r₂ =
          .root (decodeRoot hwf hnodup hsO hnomO hPm hPn r₂ hr₂) := by
        dsimp only [decodeMS_def]; dsimp only [numR, roots, U, st] at hr₂
        simp only [hr₂, ↓reduceDIte]
      rw [← hdec2, ← hdec_r2] at hmstep
      obtain ⟨i2, hi2, hdec2m, hmst⟩ := mStepB_complete hwf hnodup hsO hnomO hPm hPn hr2M hmstep
      have h2ge : ¬ (i2 < numR) := mStepB_target_ge hmst
      have hdec2m' := hdec2m
      dsimp only [decodeMS_def] at hdec2m'; dsimp only [numR, roots, U,
        st] at h2ge
      simp only [h2ge, ↓reduceDIte, MState.anon.injEq] at hdec2m'
      have hR_eq := hdec2m'.2.1
      have hc := quad_lt hr₁ hp1 hr₂ hp2
      have d := div_mod_quad hp1 hr₂ hp2 (a := r₁)
      dsimp only [q, numR, M] at d
      apply boolFixpoint_closed hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
        Option.getD_some]
      dsimp only [q, numR, M]
      rw [d.1, d.2.1, d.2.2.1, d.2.2.2]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
      exact Or.inl (Or.inl (Or.inr ⟨i2, hi2, hmst, _, hq',
        (hr2s_iff r₁ hr₁ _ hp1 i2 hi2 _ hq').mpr (by rw [hdec1, hdec2m]; exact hr2),
        (edgeUpB_iff _ _ _ _ _).mpr (hR_eq.symm ▸ hup)⟩))
    | via_jump_jump hrch hr2 hs2 =>
      intro r₁ hr₁ hdec1 r₂ hr₂ hdec2
      have ⟨hp1, hp2⟩ := hrr_lt _ _ _ _ (RootToRoot.via_jump_jump hrch hr2 hs2)
      have hlt_s : ∀ ms p₁ q₂ p₂, SubToRoot T' s OList.toFinset A ms p₁ q₂ p₂ → p₁ < q := by
        intro _ _ _ _ h; induction h with
        | root_self hdl => exact hdl.start_lt hAWF
        | direct_jump hdl _ => exact hdl.start_lt hAWF
        | via_child hdl _ _ _ _ => exact hdl.start_lt hAWF
        | eps_r _ _ ih' => exact ih'
      have hp' := hlt_s _ _ _ _ hs2
      obtain ⟨idx, hidx, hdecm, hrb⟩ := reachMSB_complete hwf hnodup hsO hnomO hPm hPn hrch
      have hc := quad_lt hr₁ hp1 hr₂ hp2
      have d := div_mod_quad hp1 hr₂ hp2 (a := r₁)
      dsimp only [q, numR, M] at d
      apply boolFixpoint_closed hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
        Option.getD_some]
      dsimp only [q, numR, M]
      rw [d.1, d.2.1, d.2.2.1, d.2.2.2]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
      exact Or.inl (Or.inr ⟨idx, hidx, hrb, _, hp',
        (hr2s_iff r₁ hr₁ _ hp1 idx hidx _ hp').mpr (by rw [hdec1, hdecm]; exact hr2),
        (hs2r_iff idx hidx _ hp' r₂ hr₂ _ hp2).mpr (by rw [hdecm, hdec2]; exact hs2)⟩)
    | trans h1 h2 ih1 ih2 =>
      intro r₁ hr₁ hdec1 r₂ hr₂ hdec2
      have ⟨hp1, hpm⟩ := hrr_lt _ _ _ _ h1
      have hp2 := (hrr_lt _ _ _ _ h2).2
      obtain ⟨r', hr', hdecr'⟩ := decodeRoot_surjective hwf hnodup hsO hnomO hPm hPn _
      have hc := quad_lt hr₁ hp1 hr₂ hp2
      have d := div_mod_quad hp1 hr₂ hp2 (a := r₁)
      dsimp only [q, numR, M] at d
      apply boolFixpoint_closed hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
        Option.getD_some]
      dsimp only [q, numR, M]
      rw [d.1, d.2.1, d.2.2.1, d.2.2.2]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
      exact Or.inr ⟨r', hr', _, hpm, ih1 r₁ hr₁ hdec1 r' hr' hdecr',
        ih2 r' hr' hdecr' r₂ hr₂ hdec2⟩
  intro r₁ hr₁ p₁ hp1 r₂ hr₂ p₂ hp2
  constructor
  · intro h
    have hc := quad_lt hr₁ hp1 hr₂ hp2
    have d := div_mod_quad hp1 hr₂ hp2 (a := r₁)
    dsimp only [q, numR, M] at d
    have h1 := hsound _ hc h (by dsimp only [q, numR, M]; rw [d.2.2.2]; exact hr₁)
      (by dsimp only [q, numR, M]; rw [d.2.1]; exact hr₂)
    dsimp only [q, numR, M] at h1
    simpa only [d.1, d.2.1, d.2.2.1, d.2.2.2] using h1
  · exact fun h => hcomp _ _ _ _ h r₁ hr₁ rfl r₂ hr₂ rfl

end Papers.arxiv_2203_09361
