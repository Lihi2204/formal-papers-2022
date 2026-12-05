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

public import Papers.arxiv_2203_09361.HornSROIQUpperSatBase
import Mathlib.Tactic.Linarith

/-!
# Soundness and Completeness of `satClosureB` against `SatFact`

This module proves `satClosureB_sound`, `satClosureB_complete`, and the six blockwise equivalence
corollaries relating `satClosureB` to `SatFact`.
-/

public section

namespace Papers.arxiv_2203_09361

theorem satClosureB_sound {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ}
    (hPm : 2 ^ T.concepts.length ≤ P) (hPn : 2 ^ T.roles.length ≤ P) :
    ∀ idx < satTotalBits OList.length T.concepts.length T.roles.length P,
      (satClosureB T s OList P).getD idx false = true →
      SatIdxProp T s OList P idx := by
  let m := T.concepts.length; let n := T.roles.length
  let twoM := satTwoM m P; let twoN := satTwoN n P; let U := satU OList.length m P
  have htwoM : satTwoM T.concepts.length P = 2 ^ T.concepts.length := min_eq_right hPm
  have htwoN : satTwoN T.roles.length P = 2 ^ T.roles.length := min_eq_right hPn
  have hUpos : 0 < U := by
    have : 1 ≤ 2 ^ T.concepts.length := Nat.one_le_two_pow
    dsimp only [U, satU_def]; dsimp only [m]; rw [htwoM]; omega
  dsimp only [satClosureB_def]
  apply boolFixpoint_sound
  intro st _ hst idx hidx hstep
  have hAct : ∀ u < U, satGetAct st u = true →
      SatFact T s OList.toFinset (.active (decodeSatNode OList m u)) := fun u hu h =>
    (satIdxProp_act T s OList P hu).mp (hst (satOffAct + u) (by
      dsimp only [satTotalBits_def, satOffRls_def, satOffRol_def, satOffCon_def, satOffEq_def,
        satOffNam_def, satOffAct_def,
        U, m, n] at hu ⊢; omega) h)
  have hNam : ∀ u < U, satGetNam U st u = true →
      SatFact T s OList.toFinset (.named (decodeSatNode OList m u)) := fun u hu h =>
    (satIdxProp_nam T s OList P hu).mp (hst (satOffNam U + u) (by
      dsimp only [satTotalBits_def, satOffRls_def, satOffRol_def, satOffCon_def, satOffEq_def,
        satOffNam_def, satOffAct_def,
        U, m, n] at hu ⊢; omega) h)
  have hEq : ∀ u < U, ∀ v < U, satGetEq U st u v = true →
      SatFact T s OList.toFinset (.eq (decodeSatNode OList m u) (decodeSatNode OList m v)) :=
    fun u hu v hv h =>
      (satIdxProp_eq T s OList P hu hv).mp (hst (satOffEq U + u * U + v) (by
        dsimp only [satTotalBits_def, satOffRls_def, satOffEq_def]; dsimp only [U, m,
          n]; nlinarith) h)
  have hCon : ∀ (i : Fin m) u, u < U → satGetCon U st i.1 u = true →
      SatFact T s OList.toFinset (.concept i (decodeSatNode OList m u)) := fun i u hu h =>
    (satIdxProp_con T s OList P hu).mp (hst (satOffCon U + i.1 * U + u) (by
      dsimp only [satTotalBits_def, satOffRls_def, satOffCon_def]; dsimp only [U, m,
        n]; nlinarith [i.2]) h)
  have hRol : ∀ (j : Fin n) u, u < U → ∀ v, v < U → satGetRol U m st j.1 u v = true →
      SatFact T s OList.toFinset (.role j (decodeSatNode OList m u) (decodeSatNode OList m v)) :=
    fun j u hu v hv h =>
      (satIdxProp_rol T s OList P hu hv).mp (hst (satOffRol U m + (j.1 * U + u) * U + v) (by
        dsimp only [satTotalBits_def, satOffRls_def, satOffRol_def]; dsimp only [U, m,
          n]; nlinarith [j.2]) h)
  have hRls : ∀ R < twoN, ∀ u < U, ∀ v < U, satGetRls U m n st R u v = true →
      SatFact T s OList.toFinset
        (.roles (maskToFinset n R) (decodeSatNode OList m u) (decodeSatNode OList m v)) :=
    fun R hR u hu v hv h =>
      (satIdxProp_rls T s OList P hu hv).mp (hst (satOffRls U m n + (R * U + u) * U + v) (by
        dsimp only [satTotalBits_def, satOffRls_def]; dsimp only [U, m, n, twoN]; nlinarith) h)
  -- Dispatch by which of the 7 blocks `idx` falls into
  by_cases h0 : idx = 0
  · subst h0
    rw [satStepB_getD_bot] at hstep
    rw [satIdxProp_bot]
    dsimp only [satStepBot_def] at hstep
    rw [List.any_eq_true] at hstep
    obtain ⟨ax, hax, hb⟩ := hstep
    cases ax with
    | conj lhs rhs =>
      cases rhs with
      | some _ => simp at hb
      | none =>
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true] at hb
        obtain ⟨u, hu, ha, hlhs⟩ := hb
        refine SatFact.ax_conj_bot hax (hAct u hu ha) fun c hc ic hic => ?_
        have hidxC := cIdx_eq_some_iff_idxOf?.mp ⟨ic.2, hic⟩
        have h1 := hlhs c hc
        rw [hidxC] at h1
        exact hCon ic u hu h1
    | _ => simp at hb
  · by_cases h1 : idx < satOffNam U
    · set u := idx - satOffAct
      have hu : u < U := by dsimp only [u, satOffAct_def, satOffNam_def] at *; omega
      have hidx_eq : idx = satOffAct + u := by dsimp only [u, satOffAct_def]; omega
      rw [hidx_eq] at hstep ⊢
      rw [satStepB_getD_act _ _ _ _ _ _ _ _ hu] at hstep
      rw [satIdxProp_act T s OList P hu]
      dsimp only [satStepAct_def] at hstep
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hstep
      rcases hstep with hlt | ⟨R, hR, v, hv, hrls⟩
      · dsimp only [decodeSatNode_def]; simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
        exact SatFact.active_ind (List.mem_toFinset.mpr (List.getElem_mem hlt))
      · exact SatFact.roles_active_r (hRls R hR v hv u hu hrls)
    · by_cases h2 : idx < satOffEq U
      · set u := idx - satOffNam U
        have hu : u < U := by dsimp only [u, satOffNam_def, satOffEq_def] at *; omega
        have hidx_eq : idx = satOffNam U + u := by unfold u; omega
        rw [hidx_eq] at hstep ⊢
        rw [satStepB_getD_nam _ _ _ _ _ _ _ _ hu] at hstep
        refine (satIdxProp_nam T s OList P hu).mpr ?_
        dsimp only [satStepNam_def] at hstep
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
          Bool.and_eq_true] at hstep
        rcases hstep with (hlt | ⟨v, hv, hnv, heqv⟩) | ⟨ax, hax, hb⟩
        · dsimp only [decodeSatNode_def]; simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hlt, Option.getD_some]
          exact SatFact.named_ind (List.mem_toFinset.mpr (List.getElem_mem hlt))
        · exact SatFact.named_eq (hNam v hv hnv) (hEq v hv u hu heqv)
        · cases ax with
          | func c r d =>
            dsimp only at hb
            cases hc : T.concepts.idxOf? c with
            | none => simp [hc] at hb
            | some ic =>
              cases hr : T.roles.idxOf? r with
              | none => simp [hc, hr] at hb
              | some jr =>
                cases hd : T.concepts.idxOf? d with
                | none => simp [hc, hr, hd] at hb
                | some id =>
                  rw [hc, hr, hd] at hb
                  obtain ⟨hic, hfc⟩ := cIdx_eq_some_iff_idxOf?.mpr hc
                  obtain ⟨hjr, hfr⟩ := rIdx_eq_some_iff_idxOf?.mpr hr
                  obtain ⟨hid, hfd⟩ := cIdx_eq_some_iff_idxOf?.mpr hd
                  simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range] at hb
                  obtain ⟨hdu, x, hx, ⟨hrol, hcx⟩, hnx⟩ := hb
                  rw [satInvTbl_getD T ⟨jr, hjr⟩] at hrol
                  exact SatFact.ax_func_named hax hfc hfr hfd
                    (hCon ⟨id, hid⟩ u hu hdu) (hRol (T.invFin ⟨jr, hjr⟩) u hu x hx hrol)
                    (hCon ⟨ic, hic⟩ x hx hcx) (hNam x hx hnx)
          | _ => simp at hb
      · by_cases h3 : idx < satOffCon U
        · set q := idx - satOffEq U
          set u := q / U; set v := q % U
          have hq : q < U * U := by dsimp only [q, satOffEq_def, satOffCon_def] at *; omega
          have hu : u < U := Nat.div_lt_of_lt_mul hq
          have hv : v < U := Nat.mod_lt _ hUpos
          have hidx_eq : idx = satOffEq U + u * U + v := by
            have hdm := Nat.div_add_mod q U
            have hq_add : satOffEq U + q = idx := by unfold q; omega
            change idx = satOffEq U + (q / U) * U + q % U
            linarith [Nat.mul_comm U (q / U)]
          rw [hidx_eq] at hstep ⊢
          rw [satStepB_getD_eq _ _ _ _ _ _ _ _ hu hv] at hstep
          refine (satIdxProp_eq T s OList P hu hv).mpr ?_
          dsimp only [satStepEq_def] at hstep
          simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hstep
          rcases hstep with (hsym | ⟨w, hw, h1', h2'⟩) | ⟨ax, hax, hb⟩
          · exact SatFact.eq_symm (hEq v hv u hu hsym)
          · exact SatFact.eq_trans (hEq u hu w hw h1') (hEq w hw v hv h2')
          · cases ax with
            | func c r d =>
              dsimp only at hb
              cases hc : T.concepts.idxOf? c with
              | none => simp [hc] at hb
              | some ic =>
                cases hr : T.roles.idxOf? r with
                | none => simp [hc, hr] at hb
                | some jr =>
                  cases hd : T.concepts.idxOf? d with
                  | none => simp [hc, hr, hd] at hb
                  | some id =>
                    rw [hc, hr, hd] at hb
                    obtain ⟨hic, hfc⟩ := cIdx_eq_some_iff_idxOf?.mpr hc
                    obtain ⟨hjr, hfr⟩ := rIdx_eq_some_iff_idxOf?.mpr hr
                    obtain ⟨hid, hfd⟩ := cIdx_eq_some_iff_idxOf?.mpr hd
                    simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range,
                      Bool.or_eq_true] at hb
                    obtain ⟨⟨⟨hdu, hdv⟩, hnv⟩, x, hx, ⟨hcx, hxv⟩, hbranch⟩ := hb
                    rw [satInvTbl_getD T ⟨jr, hjr⟩] at hbranch
                    rcases hbranch with hux | ⟨R, hR, hbit, hrls⟩
                    · exact SatFact.ax_func_eq hax hfc hfr hfd
                        (hCon ⟨id, hid⟩ u hu hdu) (hRol (T.invFin ⟨jr, hjr⟩) u hu x hx hux)
                        (hCon ⟨ic, hic⟩ x hx hcx) (hRol ⟨jr, hjr⟩ x hx v hv hxv)
                        (hCon ⟨id, hid⟩ v hv hdv) (hNam v hv hnv)
                    · rw [maskBit_eq_testBit] at hbit
                      exact SatFact.ax_func_parent_eq hax hfc hfr hfd
                        (hRls R hR u hu x hx hrls) (mem_maskToFinset.mpr hbit)
                        (hCon ⟨ic, hic⟩ x hx hcx) (hCon ⟨id, hid⟩ u hu hdu)
                        (hRol ⟨jr, hjr⟩ x hx v hv hxv) (hCon ⟨id, hid⟩ v hv hdv)
                        (hNam v hv hnv)
            | nomR c a =>
              dsimp only at hb
              cases hc : T.concepts.idxOf? c with
              | none => simp [hc] at hb
              | some ic =>
                cases ha : OList.idxOf? a with
                | none => simp [hc, ha] at hb
                | some ia =>
                  rw [hc, ha] at hb
                  obtain ⟨hic, hfc⟩ := cIdx_eq_some_iff_idxOf?.mpr hc
                  simp only [Bool.and_eq_true, beq_iff_eq] at hb
                  rcases hb with ⟨huia, hcv⟩
                  have ⟨hlt, hget, _⟩ := List.idxOf?_eq_some_iff.mp ha
                  have hdec : decodeSatNode OList m u = .ind a := by
                    rw [huia]; simp [decodeSatNode_def, hlt, List.getD_eq_getElem?_getD, hget]
                  rw [hdec]
                  exact SatFact.ax_nomR hax hfc (hCon ⟨ic, hic⟩ v hv hcv)
            | _ => simp at hb
        · by_cases h4 : idx < satOffRol U m
          · set q := idx - satOffCon U
            set i := q / U; set u := q % U
            have hq : q < m * U := by dsimp only [q, satOffCon_def, satOffRol_def] at *; omega
            have hi : i < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
            have hu : u < U := Nat.mod_lt _ hUpos
            have hidx_eq : idx = satOffCon U + i * U + u := by
              have hdm := Nat.div_add_mod q U
              have hq_add : satOffCon U + q = idx := by unfold q; omega
              change idx = satOffCon U + (q / U) * U + q % U
              linarith [Nat.mul_comm U (q / U)]
            rw [hidx_eq] at hstep ⊢
            rw [satStepB_getD_con _ _ _ _ _ _ _ _ hi hu] at hstep
            refine (satIdxProp_con T s OList P (i := ⟨i, hi⟩) hu).mpr ?_
            dsimp only [satStepCon_def] at hstep
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
              List.mem_range] at hstep
            rcases hstep with (((⟨hlt, hmem⟩ | ⟨⟨hge, hbit⟩, j, hj, v, hv, hrol⟩) |
                ⟨v, hv, hcv, heqv⟩) | ⟨ax, hax, hb⟩)
            · have hdec : decodeSatNode OList m u = .ind (OList.getD u 0) := by
                simp [decodeSatNode_def, hlt]
              have hgetC : T.concepts.getD i 0 = T.concepts.get ⟨i, hi⟩ := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
              rw [hdec]; rw [hgetC] at hmem
              exact SatFact.abox_concept (List.contains_iff_mem.mp hmem) (T.cIdx_get hwf ⟨i, hi⟩)
            · have hdec : decodeSatNode OList m u = .anon (maskToFinset m (u - OList.length)) := by
                simp [decodeSatNode_def, Nat.not_lt.mpr hge]
              have hrol' := hRol ⟨j, hj⟩ v hv u hu hrol
              rw [hdec] at hrol' ⊢
              rw [maskBit_eq_testBit] at hbit
              exact SatFact.anon_mem_concept hrol' (mem_maskToFinset.mpr hbit)
            · exact SatFact.concept_eq (hCon ⟨i, hi⟩ v hv hcv) (hEq v hv u hu heqv)
            · cases ax with
              | conj lhs rhs =>
                cases rhs with
                | none => simp at hb
                | some d =>
                  dsimp only at hb
                  cases hd : T.concepts.idxOf? d with
                  | none => simp [hd] at hb
                  | some id =>
                    rw [hd] at hb
                    obtain ⟨hid, hfd⟩ := cIdx_eq_some_iff_idxOf?.mpr hd
                    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hb
                    obtain ⟨⟨rfl, hact⟩, hlhs⟩ := hb
                    refine SatFact.ax_conj_pos hax hfd (hAct u hu hact) fun c hc ic hic => ?_
                    have hidxC := cIdx_eq_some_iff_idxOf?.mp ⟨ic.2, hic⟩
                    have h1 := hlhs c hc; rw [hidxC] at h1
                    exact hCon ic u hu h1
              | exL r c d =>
                dsimp only at hb
                cases hr : T.roles.idxOf? r with
                | none => simp [hr] at hb
                | some jr =>
                  cases hc : T.concepts.idxOf? c with
                  | none => simp [hr, hc] at hb
                  | some ic =>
                    cases hd : T.concepts.idxOf? d with
                    | none => simp [hr, hc, hd] at hb
                    | some id =>
                      rw [hr, hc, hd] at hb
                      obtain ⟨hjr, hfr⟩ := rIdx_eq_some_iff_idxOf?.mpr hr
                      obtain ⟨hic, hfc⟩ := cIdx_eq_some_iff_idxOf?.mpr hc
                      obtain ⟨hid, hfd⟩ := cIdx_eq_some_iff_idxOf?.mpr hd
                      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
                        List.mem_range] at hb
                      obtain ⟨rfl, v, hv, hrol, hcv⟩ := hb
                      exact SatFact.ax_exL_fwd hax hfr hfc hfd
                        (hRol ⟨jr, hjr⟩ u hu v hv hrol) (hCon ⟨ic, hic⟩ v hv hcv)
              | func c r d =>
                dsimp only at hb
                cases hc : T.concepts.idxOf? c with
                | none => simp [hc] at hb
                | some ic =>
                  cases hr : T.roles.idxOf? r with
                  | none => simp [hc, hr] at hb
                  | some jr =>
                    cases hd : T.concepts.idxOf? d with
                    | none => simp [hc, hr, hd] at hb
                    | some id =>
                      rw [hc, hr, hd] at hb
                      obtain ⟨hic, hfc⟩ := cIdx_eq_some_iff_idxOf?.mpr hc
                      obtain ⟨hjr, hfr⟩ := rIdx_eq_some_iff_idxOf?.mpr hr
                      obtain ⟨hid, hfd⟩ := cIdx_eq_some_iff_idxOf?.mpr hd
                      simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
                        List.mem_range] at hb
                      rw [satInvTbl_getD T ⟨jr, hjr⟩] at hb
                      rcases hb with ⟨hdu, x, hx, ⟨hcx, R, hR, hbr, hrlsR⟩,
                          S, hS, hbs, Z, hZ, ⟨hbi, hrlsS⟩, hdZ⟩ |
                        ⟨⟨hdu, hnu⟩, x, hx, ⟨hcx, hrol⟩, R, hR, hbr, Z, hZ, ⟨hbi, hrlsR⟩, hdZ⟩
                      · have hZlt : OList.length + Z < U := by
                          exact Nat.add_lt_add_left hZ OList.length
                        have hdecZ : decodeSatNode OList m (OList.length + Z) =
                            .anon (maskToFinset m Z) := by
                          simp [decodeSatNode_def]
                        have hrlsS' := hRls S hS x hx _ hZlt hrlsS
                        have hdZ' := hCon ⟨id, hid⟩ _ hZlt hdZ
                        rw [hdecZ] at hrlsS' hdZ'
                        rw [maskBit_eq_testBit] at hbr hbs hbi
                        exact SatFact.ax_func_pull_concept hax hfc hfr hfd
                          (hCon ⟨ic, hic⟩ x hx hcx) (mem_maskToFinset.mpr hbr)
                          (hRls R hR u hu x hx hrlsR) (hCon ⟨id, hid⟩ u hu hdu)
                          (mem_maskToFinset.mpr hbs) hrlsS' hdZ' (mem_maskToFinset.mpr hbi)
                      · have hZlt : OList.length + Z < U := Nat.add_lt_add_left hZ OList.length
                        have hdecZ : decodeSatNode OList m (OList.length + Z) =
                            .anon (maskToFinset m Z) := by simp [decodeSatNode_def]
                        have hrlsR' := hRls R hR x hx _ hZlt hrlsR
                        have hdZ' := hCon ⟨id, hid⟩ _ hZlt hdZ
                        rw [hdecZ] at hrlsR' hdZ'
                        rw [maskBit_eq_testBit] at hbr hbi
                        exact SatFact.ax_func_named_concept hax hfc hfr hfd
                          (hCon ⟨ic, hic⟩ x hx hcx) (mem_maskToFinset.mpr hbr) hrlsR' hdZ'
                          (hRol ⟨jr, hjr⟩ x hx u hu hrol) (hCon ⟨id, hid⟩ u hu hdu)
                          (hNam u hu hnu) (mem_maskToFinset.mpr hbi)
              | nomL a c =>
                dsimp only at hb
                cases ha : OList.idxOf? a with
                | none => simp [ha] at hb
                | some ia =>
                  cases hc : T.concepts.idxOf? c with
                  | none => simp [ha, hc] at hb
                  | some ic =>
                    rw [ha, hc] at hb
                    obtain ⟨hic, hfc⟩ := cIdx_eq_some_iff_idxOf?.mpr hc
                    simp only [Bool.and_eq_true, beq_iff_eq] at hb
                    rcases hb with ⟨hiic, huia⟩
                    have ⟨hlt, hget, _⟩ := List.idxOf?_eq_some_iff.mp ha
                    have hdec : decodeSatNode OList m u = .ind a := by
                      rw [huia]; simp [decodeSatNode_def, hlt, List.getD_eq_getElem?_getD, hget]
                    have hiEq : (⟨i, hi⟩ : Fin m) = ⟨ic, hic⟩ := Fin.ext hiic
                    rw [hdec, hiEq]
                    exact SatFact.ax_nomL hax hfc
              | _ => simp at hb
          · by_cases h5 : idx < satOffRls U m n
            · set q := idx - satOffRol U m
              set j := q / (U * U); set u := (q % (U * U)) / U; set v := q % U
              have hUUpos : 0 < U * U := Nat.mul_pos hUpos hUpos
              have hq : q < n * U * U := by dsimp only [q, satOffRol_def, satOffRls_def] at *; omega
              have hj : j < n := Nat.div_lt_of_lt_mul (by nlinarith)
              have hu : u < U := Nat.div_lt_of_lt_mul (by
                have := Nat.mod_lt q hUUpos; rwa [Nat.mul_comm])
              have hv : v < U := Nat.mod_lt _ hUpos
              have hidx_eq : idx = satOffRol U m + (j * U + u) * U + v := by
                have hdm1 := Nat.div_add_mod q (U * U)
                have hdm2 := Nat.div_add_mod (q % (U * U)) U
                have hmodU : (q % (U * U)) % U = q % U := Nat.mod_mul_left_mod q U U
                have hq_add : satOffRol U m + q = idx := by unfold q; omega
                change idx = satOffRol U m + (q / (U * U) * U + q % (U * U) / U) * U + q % U
                linarith [Nat.mul_comm (U * U) (q / (U * U)), Nat.mul_comm U (q % (U * U) / U),
                  Nat.add_mul (q / (U * U) * U) (q % (U * U) / U) U,
                  Nat.mul_assoc (q / (U * U)) U U]
              rw [hidx_eq] at hstep ⊢
              rw [satStepB_getD_rol _ _ _ _ _ _ _ _ hj hu hv] at hstep
              refine (satIdxProp_rol T s OList P (j := ⟨j, hj⟩) hu hv).mpr ?_
              dsimp only [satStepRol_def] at hstep
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
                List.mem_range] at hstep
              rcases hstep with ((⟨⟨hlu, hlv⟩, hmem⟩ | ⟨R, hR, hbj, hrls⟩) | ⟨ax, hax, hb⟩)
              · have hdu : decodeSatNode OList m u = .ind (OList.getD u 0) := by
                  simp [decodeSatNode_def, hlu]
                have hdv : decodeSatNode OList m v = .ind (OList.getD v 0) := by
                  simp [decodeSatNode_def, hlv]
                have hgetR : T.roles.getD j 0 = T.roles.get ⟨j, hj⟩ := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
                rw [hdu, hdv]; rw [hgetR] at hmem
                exact SatFact.abox_role (List.contains_iff_mem.mp hmem) (T.rIdx_get hwf ⟨j, hj⟩)
              · rw [maskBit_eq_testBit] at hbj
                exact SatFact.role_of_roles (hRls R hR u hu v hv hrls) (mem_maskToFinset.mpr hbj)
              · cases ax with
                | exR c r d =>
                  dsimp only at hb
                  cases hc : T.concepts.idxOf? c with
                  | none => simp [hc] at hb
                  | some ic =>
                    cases hr : T.roles.idxOf? r with
                    | none => simp [hc, hr] at hb
                    | some jr =>
                      cases hd : T.concepts.idxOf? d with
                      | none => simp [hc, hr, hd] at hb
                      | some id =>
                        rw [hc, hr, hd] at hb
                        obtain ⟨hic, hfc⟩ := cIdx_eq_some_iff_idxOf?.mpr hc
                        obtain ⟨hjr, hfr⟩ := rIdx_eq_some_iff_idxOf?.mpr hr
                        obtain ⟨hid, hfd⟩ := cIdx_eq_some_iff_idxOf?.mpr hd
                        simp only [Bool.and_eq_true, beq_iff_eq] at hb
                        rcases hb with ⟨⟨hjjr, hveq⟩, hcu⟩
                        have hpow : 2 ^ id < 2 ^ T.concepts.length :=
                          Nat.pow_lt_pow_right (by decide) hid
                        have hmin : min P (2 ^ id) = 2 ^ id := min_eq_right (by omega)
                        have hdec : decodeSatNode OList m v = .anon {⟨id, hid⟩} := by
                          rw [hveq, hmin]
                          simp only [decodeSatNode_def, Nat.not_lt.mpr (Nat.le_add_right _ _),
                            ↓reduceIte, Nat.add_sub_cancel_left]
                          congr 1; exact maskToFinset_two_pow ⟨id, hid⟩
                        have hjEq : (⟨j, hj⟩ : Fin n) = ⟨jr, hjr⟩ := Fin.ext hjjr
                        rw [hdec, hjEq]
                        exact SatFact.ax_exR hax hfc hfr hfd (hCon ⟨ic, hic⟩ u hu hcu)
                | func c r d =>
                  dsimp only at hb
                  cases hc : T.concepts.idxOf? c with
                  | none => simp [hc] at hb
                  | some ic =>
                    cases hr : T.roles.idxOf? r with
                    | none => simp [hc, hr] at hb
                    | some jr =>
                      cases hd : T.concepts.idxOf? d with
                      | none => simp [hc, hr, hd] at hb
                      | some id =>
                        rw [hc, hr, hd] at hb
                        obtain ⟨hic, hfc⟩ := cIdx_eq_some_iff_idxOf?.mpr hc
                        obtain ⟨hjr, hfr⟩ := rIdx_eq_some_iff_idxOf?.mpr hr
                        obtain ⟨hid, hfd⟩ := cIdx_eq_some_iff_idxOf?.mpr hd
                        simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range] at hb
                        obtain ⟨⟨⟨⟨hcu, hrol⟩, hdv⟩, hnv⟩, R, hR, ⟨hbr, hbj⟩,
                          Z, hZ, hrls, hdZ⟩ := hb
                        have hZlt : OList.length + Z < U := Nat.add_lt_add_left hZ OList.length
                        have hdecZ : decodeSatNode OList m (OList.length + Z) =
                            .anon (maskToFinset m Z) := by simp [decodeSatNode_def]
                        have hrls' := hRls R hR u hu _ hZlt hrls
                        have hdZ' := hCon ⟨id, hid⟩ _ hZlt hdZ
                        rw [hdecZ] at hrls' hdZ'
                        rw [maskBit_eq_testBit] at hbr hbj
                        exact SatFact.ax_func_named_role hax hfc hfr hfd
                          (hCon ⟨ic, hic⟩ u hu hcu) (mem_maskToFinset.mpr hbr) hrls' hdZ'
                          (hRol ⟨jr, hjr⟩ u hu v hv hrol) (hCon ⟨id, hid⟩ v hv hdv)
                          (hNam v hv hnv) (mem_maskToFinset.mpr hbj)
                | _ => simp at hb
            · set q := idx - satOffRls U m n
              set R := q / (U * U); set u := (q % (U * U)) / U; set v := q % U
              have hUUpos : 0 < U * U := Nat.mul_pos hUpos hUpos
              have hq : q < twoN * U * U := by
                dsimp only [q, satTotalBits_def, satOffRls_def] at *; dsimp only [U, m, n,
                  twoN] at *; omega
              have hR : R < twoN := Nat.div_lt_of_lt_mul (by nlinarith)
              have hu : u < U := Nat.div_lt_of_lt_mul (by
                have := Nat.mod_lt q hUUpos; rwa [Nat.mul_comm])
              have hv : v < U := Nat.mod_lt _ hUpos
              have hidx_eq : idx = satOffRls U m n + (R * U + u) * U + v := by
                have hdm1 := Nat.div_add_mod q (U * U)
                have hdm2 := Nat.div_add_mod (q % (U * U)) U
                have hmodU : (q % (U * U)) % U = q % U := Nat.mod_mul_left_mod q U U
                have hq_add : satOffRls U m n + q = idx := by unfold q; omega
                change idx = satOffRls U m n + (q / (U * U) * U + q % (U * U) / U) * U + q % U
                linarith [Nat.mul_comm (U * U) (q / (U * U)), Nat.mul_comm U (q % (U * U) / U),
                  Nat.add_mul (q / (U * U) * U) (q % (U * U) / U) U,
                  Nat.mul_assoc (q / (U * U)) U U]
              rw [hidx_eq] at hstep ⊢
              rw [satStepB_getD_rls _ _ _ _ _ _ _ _ hR hu hv] at hstep
              refine (satIdxProp_rls T s OList P hu hv).mpr ?_
              dsimp only [satStepRls_def] at hstep
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
                List.mem_range] at hstep
              rcases hstep with ((((⟨j, hj, hReq, hrol⟩ | ⟨hnu, R0, hR0, hReq, hrls0⟩) |
                  ⟨u0, hu0, hrls0, heq0⟩) | ⟨v0, hv0, hrls0, heq0⟩) | ⟨ax, hax, hb⟩)
              · rw [hReq, satSupTbl_getD_eq hPn ⟨j, hj⟩, maskToFinset_finsetToMask]
                exact SatFact.roles_of_role (hRol ⟨j, hj⟩ u hu v hv hrol)
              · rw [hReq, satInvMaskTbl_getD hwf hPn (by omega), maskToFinset_finsetToMask]
                exact SatFact.roles_inv_named (hRls R0 hR0 v hv u hu hrls0) (hNam u hu hnu)
              · exact SatFact.roles_eq_l (hRls R hR u0 hu0 v hv hrls0) (hEq u0 hu0 u hu heq0)
              · exact SatFact.roles_eq_r (hRls R hR u hu v0 hv0 hrls0) (hEq v0 hv0 v hv heq0)
              · cases ax with
                | exL r c d =>
                  dsimp only at hb
                  cases hr : T.roles.idxOf? r with
                  | none => simp [hr] at hb
                  | some jr =>
                    cases hc : T.concepts.idxOf? c with
                    | none => simp [hr, hc] at hb
                    | some ic =>
                      cases hd : T.concepts.idxOf? d with
                      | none => simp [hr, hc, hd] at hb
                      | some id =>
                        rw [hr, hc, hd] at hb
                        obtain ⟨hjr, hfr⟩ := rIdx_eq_some_iff_idxOf?.mpr hr
                        obtain ⟨hic, hfc⟩ := cIdx_eq_some_iff_idxOf?.mpr hc
                        obtain ⟨hid, hfd⟩ := cIdx_eq_some_iff_idxOf?.mpr hd
                        simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
                          List.mem_range, beq_iff_eq] at hb
                        obtain ⟨⟨⟨_, hcu⟩, hbi⟩, Y, hY, hveq, hrlsY⟩ := hb
                        rw [satInvTbl_getD T ⟨jr, hjr⟩, maskBit_eq_testBit] at hbi
                        have hYlt : OList.length + Y < U := Nat.add_lt_add_left hY OList.length
                        have hpow : 2 ^ id < 2 ^ T.concepts.length :=
                          Nat.pow_lt_pow_right (by decide) hid
                        have hmin1 : min P (2 ^ id) = 2 ^ id := min_eq_right (by omega)
                        have hYltM : Y < 2 ^ T.concepts.length := by rw [← htwoM]; exact hY
                        have hor : Y ||| 2 ^ id < 2 ^ T.concepts.length :=
                          or_lt_two_pow hYltM hpow
                        have hmin2 : min P (Y ||| min P (2 ^ id)) = Y ||| 2 ^ id := by
                          rw [hmin1]; exact min_eq_right (by omega)
                        have hdecY : decodeSatNode OList m (OList.length + Y) =
                            .anon (maskToFinset m Y) := by simp [decodeSatNode_def]
                        have hdecV : decodeSatNode OList m v =
                            .anon (insert ⟨id, hid⟩ (maskToFinset m Y)) := by
                          rw [hveq, hmin2]
                          simp only [decodeSatNode_def, Nat.not_lt.mpr (Nat.le_add_right _ _),
                            ↓reduceIte, Nat.add_sub_cancel_left]
                          congr 1; exact maskToFinset_insert ⟨id, hid⟩
                        have hrlsY' := hRls R hR u hu _ hYlt hrlsY
                        rw [hdecY] at hrlsY'; rw [hdecV]
                        exact SatFact.ax_exL_anon hax hfr hfc hfd (hCon ⟨ic, hic⟩ u hu hcu)
                          hrlsY' (mem_maskToFinset.mpr hbi)
                | func c r d =>
                  dsimp only at hb
                  cases hc : T.concepts.idxOf? c with
                  | none => simp [hc] at hb
                  | some ic =>
                    cases hr : T.roles.idxOf? r with
                    | none => simp [hc, hr] at hb
                    | some jr =>
                      cases hd : T.concepts.idxOf? d with
                      | none => simp [hc, hr, hd] at hb
                      | some id =>
                        rw [hc, hr, hd] at hb
                        obtain ⟨hic, hfc⟩ := cIdx_eq_some_iff_idxOf?.mpr hc
                        obtain ⟨hjr, hfr⟩ := rIdx_eq_some_iff_idxOf?.mpr hr
                        obtain ⟨hid, hfd⟩ := cIdx_eq_some_iff_idxOf?.mpr hd
                        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
                          List.any_eq_true, List.mem_range, beq_iff_eq] at hb
                        rw [satInvTbl_getD T ⟨jr, hjr⟩] at hb
                        rcases hb with ⟨⟨_, hcu⟩, R1, hR1, hb1, R2, hR2, ⟨hb2, hReq⟩,
                            Y, hY, ⟨hrls1, hdY⟩, Z, hZ, ⟨hveq, hrls2⟩, hdZ⟩ |
                          ⟨⟨hcv, hdu⟩, R1, hR1, ⟨hb1, hrls1⟩, S, hS, ⟨hbS, hReq⟩,
                            Z, hZ, hrlsS, hdZ⟩
                        · have hYlt : OList.length + Y < U := Nat.add_lt_add_left hY OList.length
                          have hZlt : OList.length + Z < U := Nat.add_lt_add_left hZ OList.length
                          have hR1lt : R1 < 2 ^ T.roles.length := by rw [← htwoN]; exact hR1
                          have hR2lt : R2 < 2 ^ T.roles.length := by rw [← htwoN]; exact hR2
                          have hYltM : Y < 2 ^ T.concepts.length := by rw [← htwoM]; exact hY
                          have hZltM : Z < 2 ^ T.concepts.length := by rw [← htwoM]; exact hZ
                          have hminR : min P (R1 ||| R2) = R1 ||| R2 :=
                            min_eq_right (le_trans (Nat.le_of_lt (or_lt_two_pow hR1lt hR2lt)) hPn)
                          have hminY : min P (Y ||| Z) = Y ||| Z :=
                            min_eq_right (le_trans (Nat.le_of_lt (or_lt_two_pow hYltM hZltM)) hPm)
                          have hdecY : decodeSatNode OList m (OList.length + Y) =
                              .anon (maskToFinset m Y) := by simp [decodeSatNode_def]
                          have hdecZ : decodeSatNode OList m (OList.length + Z) =
                              .anon (maskToFinset m Z) := by simp [decodeSatNode_def]
                          have hdecYZ : decodeSatNode OList m v =
                              .anon (maskToFinset m Y ∪ maskToFinset m Z) := by
                            rw [hveq, hminY]; simp [decodeSatNode_def, maskToFinset_or]
                          have hrls1' := hRls R1 hR1 u hu _ hYlt hrls1
                          have hdY' := hCon ⟨id, hid⟩ _ hYlt hdY
                          have hrls2' := hRls R2 hR2 u hu _ hZlt hrls2
                          have hdZ' := hCon ⟨id, hid⟩ _ hZlt hdZ
                          rw [hdecY] at hrls1' hdY'; rw [hdecZ] at hrls2' hdZ'
                          rw [hReq, hminR, maskToFinset_or, hdecYZ]
                          rw [maskBit_eq_testBit] at hb1 hb2
                          exact SatFact.ax_func_merge hax hfc hfr hfd (hCon ⟨ic, hic⟩ u hu hcu)
                            (mem_maskToFinset.mpr hb1) hrls1' hdY'
                            (mem_maskToFinset.mpr hb2) hrls2' hdZ'
                        · have hZlt : OList.length + Z < U := Nat.add_lt_add_left hZ OList.length
                          have hR1lt : R1 < 2 ^ T.roles.length := by rw [← htwoN]; exact hR1
                          have hSlt : S < 2 ^ T.roles.length := by rw [← htwoN]; exact hS
                          have hdecZ : decodeSatNode OList m (OList.length + Z) =
                              .anon (maskToFinset m Z) := by simp [decodeSatNode_def]
                          have hrlsS' := hRls S hS v hv _ hZlt hrlsS
                          have hdZ' := hCon ⟨id, hid⟩ _ hZlt hdZ
                          rw [hdecZ] at hrlsS' hdZ'
                          have hinvS : (satInvMaskTbl T P).getD S 0 =
                              finsetToMask (T.invFinset (maskToFinset n S)) :=
                            satInvMaskTbl_getD hwf hPn hSlt
                          have hminR : min P (R1 ||| (satInvMaskTbl T P).getD S 0) =
                              R1 ||| finsetToMask (T.invFinset (maskToFinset n S)) := by
                            rw [hinvS]
                            exact min_eq_right (le_trans (Nat.le_of_lt (or_lt_two_pow hR1lt
                              (finsetToMask_lt _))) hPn)
                          rw [hReq, hminR, maskToFinset_or, maskToFinset_finsetToMask]
                          rw [maskBit_eq_testBit] at hb1 hbS
                          exact SatFact.ax_func_pull_roles hax hfc hfr hfd
                            (hCon ⟨ic, hic⟩ v hv hcv) (mem_maskToFinset.mpr hb1)
                            (hRls R1 hR1 u hu v hv hrls1) (hCon ⟨id, hid⟩ u hu hdu)
                            (mem_maskToFinset.mpr hbS) hrlsS' hdZ'
                | _ => simp at hb

theorem satClosureB_complete {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ}
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T.concepts.length ≤ P) (hPn : 2 ^ T.roles.length ≤ P)
    {q : SatQuery T.concepts.length T.roles.length}
    (hq : SatFact T s OList.toFinset q) :
    let m := T.concepts.length; let n := T.roles.length
    let U := satU OList.length m P; let st := satClosureB T s OList P
    match q with
    | .bot => satGetBot st = true
    | .active u => SatNodeInO OList u ∧ satGetAct st (encodeSatNode OList u) = true
    | .named u => SatNodeInO OList u ∧ satGetNam U st (encodeSatNode OList u) = true
    | .eq u v => SatNodeInO OList u ∧ SatNodeInO OList v ∧
        satGetEq U st (encodeSatNode OList u) (encodeSatNode OList v) = true
    | .concept i u => SatNodeInO OList u ∧
        satGetCon U st i.1 (encodeSatNode OList u) = true
    | .role j u v => SatNodeInO OList u ∧ SatNodeInO OList v ∧
        satGetRol U m st j.1 (encodeSatNode OList u) (encodeSatNode OList v) = true
    | .roles R u v => SatNodeInO OList u ∧ SatNodeInO OList v ∧
        satGetRls U m n st (finsetToMask R) (encodeSatNode OList u) (encodeSatNode OList v) = true
    := by
  let m := T.concepts.length; let n := T.roles.length
  let twoM := satTwoM m P; let twoN := satTwoN n P; let U := satU OList.length m P
  have htwoM : satTwoM T.concepts.length P = 2 ^ T.concepts.length := min_eq_right hPm
  have htwoN : satTwoN T.roles.length P = 2 ^ T.roles.length := min_eq_right hPn
  have hUpos : 0 < U := by
    have : 1 ≤ 2 ^ T.concepts.length := Nat.one_le_two_pow
    dsimp only [U, satU_def]; dsimp only [m]; rw [htwoM]; omega
  have hcl_bot : satStepBot T OList P (satClosureB T s OList P) = true →
      satGetBot (satClosureB T s OList P) = true := fun h => by
    dsimp only [satGetBot_def, satClosureB_def]
    apply boolFixpoint_closed (by
      dsimp only [satTotalBits_def, satOffRls_def, U, m, n]; omega)
    rw [satStepB_getD_bot]; exact h
  have hcl_act : ∀ {u}, u < U → satStepAct T OList P (satClosureB T s OList P) u = true →
      satGetAct (satClosureB T s OList P) u = true := fun hu h => by
    dsimp only [satGetAct_def, satClosureB_def]
    apply boolFixpoint_closed (by
      dsimp only [satTotalBits_def, satOffRls_def, satOffRol_def, satOffCon_def, satOffEq_def,
        satOffNam_def, satOffAct_def,
        U, m, n] at hu ⊢; omega)
    rw [satStepB_getD_act _ _ _ _ _ _ _ _ hu]; exact h
  have hcl_nam : ∀ {u}, u < U →
      satStepNam T OList P (satInvTbl T) (satClosureB T s OList P) u = true →
      satGetNam U (satClosureB T s OList P) u = true := fun hu h => by
    dsimp only [satGetNam_def, satClosureB_def]
    apply boolFixpoint_closed (by
      dsimp only [satTotalBits_def, satOffRls_def, satOffRol_def, satOffCon_def, satOffEq_def,
        satOffNam_def, satOffAct_def,
        U, m, n] at hu ⊢; omega)
    rw [satStepB_getD_nam _ _ _ _ _ _ _ _ hu]; exact h
  have hcl_eq : ∀ {u v}, u < U → v < U →
      satStepEq T OList P (satInvTbl T) (satClosureB T s OList P) u v = true →
      satGetEq U (satClosureB T s OList P) u v = true := fun hu hv h => by
    dsimp only [satGetEq_def, satClosureB_def]
    apply boolFixpoint_closed (by
      dsimp only [satTotalBits_def, satOffRls_def, satOffRol_def, satOffCon_def, satOffEq_def,
        satOffNam_def, satOffAct_def,
        U, m, n]; nlinarith)
    rw [satStepB_getD_eq _ _ _ _ _ _ _ _ hu hv]; exact h
  have hcl_con : ∀ {i : Fin T.concepts.length} {u}, u < U →
      satStepCon T s OList P (satInvTbl T) (satClosureB T s OList P) i.1 u = true →
      satGetCon U (satClosureB T s OList P) i.1 u = true := fun {i u} hu h => by
    dsimp only [satGetCon_def, satClosureB_def]; dsimp only [U, m, n]
    apply boolFixpoint_closed (by
      dsimp only [satTotalBits_def, satOffRls_def, satOffRol_def, satOffCon_def, satOffEq_def,
        satOffNam_def, satOffAct_def]
      nlinarith [i.2])
    rw [satStepB_getD_con _ _ _ _ _ _ _ _ i.2 hu]; exact h
  have hcl_rol : ∀ {j : Fin T.roles.length} {u v}, u < U → v < U →
      satStepRol T s OList P (satClosureB T s OList P) j.1 u v = true →
      satGetRol U m (satClosureB T s OList P) j.1 u v = true := fun {j u v} hu hv h => by
    dsimp only [satGetRol_def, satClosureB_def]; dsimp only [U, m, n]
    apply boolFixpoint_closed (by
      dsimp only [satTotalBits_def, satOffRls_def, satOffRol_def, satOffCon_def, satOffEq_def,
        satOffNam_def, satOffAct_def]
      nlinarith [j.2])
    rw [satStepB_getD_rol _ _ _ _ _ _ _ _ j.2 hu hv]; exact h
  have hcl_rls : ∀ {R u v}, R < satTwoN T.roles.length P → u < U → v < U →
      satStepRls T OList P (satInvTbl T) (satSupTbl T P) (satInvMaskTbl T P)
        (satClosureB T s OList P) R u v = true →
      satGetRls U m n (satClosureB T s OList P) R u v = true := fun hR hu hv h => by
    dsimp only [satGetRls_def, satClosureB_def]; dsimp only [U, m, n]
    apply boolFixpoint_closed (by
      dsimp only [satTotalBits_def, satOffRls_def, satOffRol_def, satOffCon_def, satOffEq_def,
        satOffNam_def, satOffAct_def]
      nlinarith)
    rw [satStepB_getD_rls _ _ _ _ _ _ _ _ hR hu hv]; exact h
  have hIndIdx : ∀ {a}, a ∈ OList →
      ∃ ia, OList.idxOf? a = some ia ∧ ia < OList.length ∧ OList.getD ia 0 = a ∧
      encodeSatNode (m := m) OList (.ind a) = ia := fun {a} ha => by
    cases h : OList.idxOf? a with
    | none => exact absurd ha (List.idxOf?_eq_none_iff.mp h)
    | some ia =>
      have ⟨hlt, hget, _⟩ := List.idxOf?_eq_some_iff.mp h
      exact ⟨ia, rfl, hlt, by simp [List.getD_eq_getElem?_getD, hlt, hget], by
        simp [encodeSatNode_eq1, h]⟩
  induction hq with
  | active_ind ha =>
    have haL : _ ∈ OList := List.mem_toFinset.mp ha
    obtain ⟨ia, _, hlt, _, henc⟩ := hIndIdx haL
    refine ⟨haL, hcl_act (encodeSatNode_lt hPm haL) ?_⟩
    dsimp only [satStepAct_def]; rw [henc]; simp [hlt]
  | named_ind ha =>
    have haL : _ ∈ OList := List.mem_toFinset.mp ha
    obtain ⟨ia, _, hlt, _, henc⟩ := hIndIdx haL
    refine ⟨haL, hcl_nam (encodeSatNode_lt hPm haL) ?_⟩
    dsimp only [satStepNam_def]; rw [henc]; simp [hlt]
  | @abox_concept c a i hm hi =>
    have haL : a ∈ OList := List.mem_toFinset.mp (hsO (mem_adom_of_mem_state hm List.mem_cons_self))
    obtain ⟨ia, _, hlt, hget, henc⟩ := hIndIdx haL
    refine ⟨haL, hcl_con (encodeSatNode_lt hPm haL) ?_⟩
    dsimp only [satStepCon_def]; rw [henc]
    have hgc : T.concepts.getD i.1 0 = c := by
      have := T.get_cIdx hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
      simpa [List.get_eq_getElem] using this
    rw [hget, hgc]
    simp [hlt, hm]
  | @abox_role r a b j hm hj =>
    have haL : a ∈ OList := List.mem_toFinset.mp (hsO (mem_adom_of_mem_state hm List.mem_cons_self))
    have hbL : b ∈ OList := List.mem_toFinset.mp
      (hsO (mem_adom_of_mem_state hm (List.mem_cons_of_mem _ List.mem_cons_self)))
    obtain ⟨ia, _, hlta, hgeta, henca⟩ := hIndIdx haL
    obtain ⟨ib, _, hltb, hgetb, hencb⟩ := hIndIdx hbL
    refine ⟨haL, hbL, hcl_rol (encodeSatNode_lt hPm haL) (encodeSatNode_lt hPm hbL) ?_⟩
    dsimp only [satStepRol_def]; rw [henca, hencb]
    have hgr : T.roles.getD j.1 0 = r := by
      have := T.get_rIdx hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]
      simpa [List.get_eq_getElem] using this
    rw [hgeta, hgetb, hgr]
    simp [hlta, hltb, hm]
  | @role_of_roles R u v j _ hj ih =>
    obtain ⟨huO, hvO, hrls⟩ := ih
    refine ⟨huO, hvO, hcl_rol (encodeSatNode_lt hPm huO) (encodeSatNode_lt hPm hvO) ?_⟩
    dsimp only [satStepRol_def]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range]
    left; right
    exact ⟨finsetToMask R,
      (by dsimp only [satTwoN_def]; rw [min_eq_right hPn]; exact finsetToMask_lt R), by
      rw [Bool.and_eq_true, maskBit_eq_testBit, testBit_finsetToMask]
      exact ⟨by simp [j.2, hj], hrls⟩⟩
  | @roles_of_role j u v _ ih =>
    obtain ⟨huO, hvO, hrol⟩ := ih
    refine ⟨huO, hvO, hcl_rls (by rw [htwoN]; exact finsetToMask_lt _)
      (encodeSatNode_lt hPm huO) (encodeSatNode_lt hPm hvO) ?_⟩
    dsimp only [satStepRls_def]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    left; left; left; left
    exact ⟨j.1, j.2, (satSupTbl_getD_eq hPn j).symm, hrol⟩
  | @roles_inv_named R u v _ _ ihR ihN =>
    obtain ⟨huO, hvO, hrls⟩ := ihR
    obtain ⟨_, hnv⟩ := ihN
    refine ⟨hvO, huO, hcl_rls (by rw [htwoN]; exact finsetToMask_lt _)
      (encodeSatNode_lt hPm hvO) (encodeSatNode_lt hPm huO) ?_⟩
    dsimp only [satStepRls_def]
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq]
    left; left; left; right
    refine ⟨hnv, finsetToMask R,
      (by dsimp only [satTwoN_def]; rw [min_eq_right hPn]; exact finsetToMask_lt R),
      ?_, hrls⟩
    rw [satInvMaskTbl_getD hwf hPn (finsetToMask_lt R), maskToFinset_finsetToMask]
  | @roles_active_r R u v _ ih =>
    obtain ⟨huO, hvO, hrls⟩ := ih
    refine ⟨hvO, hcl_act (encodeSatNode_lt hPm hvO) ?_⟩
    dsimp only [satStepAct_def]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range]
    right
    exact ⟨finsetToMask R,
      (by dsimp only [satTwoN_def]; rw [min_eq_right hPn]; exact finsetToMask_lt R),
      encodeSatNode OList u, encodeSatNode_lt hPm huO, hrls⟩
  | @anon_mem_concept j u X i _ hi ih =>
    obtain ⟨huO, _, hrol⟩ := ih
    refine ⟨trivial, hcl_con (encodeSatNode_lt hPm trivial) ?_⟩
    dsimp only [satStepCon_def]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_range]
    left; left; right
    refine ⟨⟨by simp [encodeSatNode_eq2], ?_⟩, j.1, j.2, encodeSatNode OList u,
      encodeSatNode_lt hPm huO, hrol⟩
    simp only [encodeSatNode_eq2, Nat.add_sub_cancel_left, maskBit_eq_testBit, testBit_finsetToMask]
    simp [i.2, hi]
  | eq_symm _ ih =>
    obtain ⟨huO, hvO, heq⟩ := ih
    refine ⟨hvO, huO, hcl_eq (encodeSatNode_lt hPm hvO) (encodeSatNode_lt hPm huO) ?_⟩
    dsimp only [satStepEq_def]; simp [heq]
  | eq_trans _ _ ih1 ih2 =>
    obtain ⟨huO, hvO, h1⟩ := ih1
    obtain ⟨_, hwO, h2⟩ := ih2
    refine ⟨huO, hwO, hcl_eq (encodeSatNode_lt hPm huO) (encodeSatNode_lt hPm hwO) ?_⟩
    dsimp only [satStepEq_def]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    left; right
    exact ⟨encodeSatNode OList _, encodeSatNode_lt hPm hvO, h1, h2⟩
  | concept_eq _ _ ihC ihE =>
    obtain ⟨huO, hcu⟩ := ihC
    obtain ⟨_, hvO, heq⟩ := ihE
    refine ⟨hvO, hcl_con (encodeSatNode_lt hPm hvO) ?_⟩
    dsimp only [satStepCon_def]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    left; right
    exact ⟨encodeSatNode OList _, encodeSatNode_lt hPm huO, hcu, heq⟩
  | named_eq _ _ ihN ihE =>
    obtain ⟨huO, hnu⟩ := ihN
    obtain ⟨_, hvO, heq⟩ := ihE
    refine ⟨hvO, hcl_nam (encodeSatNode_lt hPm hvO) ?_⟩
    dsimp only [satStepNam_def]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    left; right
    exact ⟨encodeSatNode OList _, encodeSatNode_lt hPm huO, hnu, heq⟩
  | roles_eq_l _ _ ihR ihE =>
    obtain ⟨huO, hvO, hrls⟩ := ihR
    obtain ⟨_, hwO, heq⟩ := ihE
    refine ⟨hwO, hvO, hcl_rls (by rw [htwoN]; exact finsetToMask_lt _)
      (encodeSatNode_lt hPm hwO) (encodeSatNode_lt hPm hvO) ?_⟩
    dsimp only [satStepRls_def]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    left; left; right
    exact ⟨encodeSatNode OList _, encodeSatNode_lt hPm huO, hrls, heq⟩
  | roles_eq_r _ _ ihR ihE =>
    obtain ⟨huO, hvO, hrls⟩ := ihR
    obtain ⟨_, hwO, heq⟩ := ihE
    refine ⟨huO, hwO, hcl_rls (by rw [htwoN]; exact finsetToMask_lt _)
      (encodeSatNode_lt hPm huO) (encodeSatNode_lt hPm hwO) ?_⟩
    dsimp only [satStepRls_def]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    left; right
    exact ⟨encodeSatNode OList _, encodeSatNode_lt hPm hvO, hrls, heq⟩
  | ax_conj_pos hax hd _ _ ihAct ihLhs =>
    obtain ⟨huO, hact⟩ := ihAct
    refine ⟨huO, hcl_con (encodeSatNode_lt hPm huO) ?_⟩
    dsimp only [satStepCon_def]
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨.conj _ (some _), hax, ?_⟩
    have hid := cIdx_eq_some_iff_idxOf?.mp ⟨_, hd⟩
    simp only [hid, beq_self_eq_true, hact, Bool.true_and, List.all_eq_true]
    intro c hc
    cases hci : T.concepts.idxOf? c with
    | none => rfl
    | some ic =>
      obtain ⟨hic, hfc⟩ := cIdx_eq_some_iff_idxOf?.mpr hci
      exact (ihLhs c hc ⟨ic, hic⟩ hfc).2
  | ax_conj_bot hax _ _ ihAct ihLhs =>
    obtain ⟨huO, hact⟩ := ihAct
    apply hcl_bot
    dsimp only [satStepBot_def]
    rw [List.any_eq_true]
    refine ⟨.conj _ none, hax, ?_⟩
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true]
    refine ⟨encodeSatNode OList _, encodeSatNode_lt hPm huO, hact, fun c hc => ?_⟩
    cases hci : T.concepts.idxOf? c with
    | none => rfl
    | some ic =>
      obtain ⟨hic, hfc⟩ := cIdx_eq_some_iff_idxOf?.mpr hci
      exact (ihLhs c hc ⟨ic, hic⟩ hfc).2
  | @ax_exR c r d ic id jr u hax hc hr hd _ ih =>
    obtain ⟨huO, hcu⟩ := ih
    refine ⟨huO, trivial, hcl_rol (encodeSatNode_lt hPm huO) (encodeSatNode_lt hPm trivial) ?_⟩
    dsimp only [satStepRol_def]
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨.exR c r d, hax, ?_⟩
    have hic := cIdx_eq_some_iff_idxOf?.mp ⟨ic.2, hc⟩
    have hjr := rIdx_eq_some_iff_idxOf?.mp ⟨jr.2, hr⟩
    have hid := cIdx_eq_some_iff_idxOf?.mp ⟨id.2, hd⟩
    have hpow : 2 ^ id.1 < 2 ^ T.concepts.length := Nat.pow_lt_pow_right (by decide) id.2
    have hmin : min P (2 ^ id.1) = 2 ^ id.1 := min_eq_right (by omega)
    simp only [hic, hjr, hid, beq_self_eq_true, Bool.true_and, hcu, Bool.and_true, beq_iff_eq]
    simp [encodeSatNode_eq2, finsetToMask_def, Finset.sum_singleton, hmin]
  | @ax_exL_fwd r c d jr ic id u v hax hr hc hd _ _ ihR ihC =>
    obtain ⟨huO, hvO, hrol⟩ := ihR
    obtain ⟨_, hcv⟩ := ihC
    refine ⟨huO, hcl_con (encodeSatNode_lt hPm huO) ?_⟩
    dsimp only [satStepCon_def]
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨.exL r c d, hax, ?_⟩
    have hjr := rIdx_eq_some_iff_idxOf?.mp ⟨jr.2, hr⟩
    have hic := cIdx_eq_some_iff_idxOf?.mp ⟨ic.2, hc⟩
    have hid := cIdx_eq_some_iff_idxOf?.mp ⟨id.2, hd⟩
    simp only [hjr, hic, hid, beq_self_eq_true, Bool.true_and, List.any_eq_true, List.mem_range,
      Bool.and_eq_true]
    exact ⟨encodeSatNode OList v, encodeSatNode_lt hPm hvO, hrol, hcv⟩
  | @ax_exL_anon r c d jr ic id R u Y hax hr hc hd _ _ hmem ihC ihR =>
    obtain ⟨huO, hcu⟩ := ihC
    obtain ⟨_, _, hrls⟩ := ihR
    refine ⟨huO, trivial, hcl_rls (by rw [htwoN]; exact finsetToMask_lt R)
      (encodeSatNode_lt hPm huO) (encodeSatNode_lt hPm trivial) ?_⟩
    dsimp only [satStepRls_def]
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨.exL r c d, hax, ?_⟩
    have hjr := rIdx_eq_some_iff_idxOf?.mp ⟨jr.2, hr⟩
    have hic := cIdx_eq_some_iff_idxOf?.mp ⟨ic.2, hc⟩
    have hid := cIdx_eq_some_iff_idxOf?.mp ⟨id.2, hd⟩
    simp only [hjr, hic, hid, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_range, beq_iff_eq]
    refine ⟨⟨⟨by simp [encodeSatNode_eq2], hcu⟩, ?_⟩, finsetToMask Y,
      by dsimp only [satTwoM_def]; rw [min_eq_right hPm]; exact finsetToMask_lt Y, ?_, hrls⟩
    · rw [satInvTbl_getD T jr, maskBit_eq_testBit, testBit_finsetToMask]
      simp [(T.invFin jr).2, hmem]
    · simp only [encodeSatNode_eq2]
      congr 1
      have hpow : 2 ^ id.1 < 2 ^ T.concepts.length := Nat.pow_lt_pow_right (by decide) id.2
      have hmin1 : min P (2 ^ id.1) = 2 ^ id.1 := min_eq_right (by omega)
      have hor : finsetToMask Y ||| 2 ^ id.1 < 2 ^ T.concepts.length :=
        or_lt_two_pow (finsetToMask_lt Y) hpow
      rw [hmin1, min_eq_right (by omega)]
      rw [← maskToFinset_finsetToMask (S := Y), ← maskToFinset_insert,
        finsetToMask_maskToFinset hor, maskToFinset_finsetToMask]
  | ax_func_eq hax hc hr hd _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    obtain ⟨hyO, hdy⟩ := ih1; obtain ⟨_, hxO, hyx⟩ := ih2; obtain ⟨_, hcx⟩ := ih3
    obtain ⟨_, hzO, hxz⟩ := ih4; obtain ⟨_, hdz⟩ := ih5; obtain ⟨_, hnz⟩ := ih6
    refine ⟨hyO, hzO, hcl_eq (encodeSatNode_lt hPm hyO) (encodeSatNode_lt hPm hzO) ?_⟩
    dsimp only [satStepEq_def]
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨.func _ _ _, hax, ?_⟩
    have hic := cIdx_eq_some_iff_idxOf?.mp ⟨_, hc⟩
    have hjr := rIdx_eq_some_iff_idxOf?.mp ⟨_, hr⟩
    have hid := cIdx_eq_some_iff_idxOf?.mp ⟨_, hd⟩
    simp only [hic, hjr, hid, Bool.and_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true]
    refine ⟨⟨⟨hdy, hdz⟩, hnz⟩, encodeSatNode OList _, encodeSatNode_lt hPm hxO,
      ⟨hcx, hxz⟩, Or.inl ?_⟩
    rwa [satInvTbl_getD T _]
  | @ax_func_merge c r d ic id jr x R S Y Z hax hc hr hd _ hrR _ _ hrS _ _
      ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨hxO, hcx⟩ := ih1; obtain ⟨_, _, hR⟩ := ih2; obtain ⟨_, hdY⟩ := ih3
    obtain ⟨_, _, hS⟩ := ih4; obtain ⟨_, hdZ⟩ := ih5
    refine ⟨hxO, trivial, hcl_rls (by rw [htwoN]; exact finsetToMask_lt _)
      (encodeSatNode_lt hPm hxO) (encodeSatNode_lt hPm trivial) ?_⟩
    dsimp only [satStepRls_def]
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨.func _ _ _, hax, ?_⟩
    have hic := cIdx_eq_some_iff_idxOf?.mp ⟨_, hc⟩
    have hjr := rIdx_eq_some_iff_idxOf?.mp ⟨_, hr⟩
    have hid := cIdx_eq_some_iff_idxOf?.mp ⟨_, hd⟩
    simp only [hic, hjr, hid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.mem_range, beq_iff_eq]
    left
    refine ⟨⟨by simp [encodeSatNode_eq2], hcx⟩, finsetToMask R,
      by rw [htwoN]; exact finsetToMask_lt R, ?_, finsetToMask S,
      by rw [htwoN]; exact finsetToMask_lt S, ⟨?_, ?_⟩, finsetToMask Y,
      by rw [htwoM]; exact finsetToMask_lt Y, ⟨hR, hdY⟩, finsetToMask Z,
      by rw [htwoM]; exact finsetToMask_lt Z, ⟨?_, hS⟩, hdZ⟩
    · rw [maskBit_eq_testBit, testBit_finsetToMask]; simp [hrR]
    · rw [maskBit_eq_testBit, testBit_finsetToMask]; simp [hrS]
    · have hor := or_lt_two_pow (finsetToMask_lt R) (finsetToMask_lt S)
      rw [min_eq_right (le_trans (Nat.le_of_lt hor) hPn), ← finsetToMask_maskToFinset hor,
        maskToFinset_or, maskToFinset_finsetToMask, maskToFinset_finsetToMask]
    · simp only [encodeSatNode_eq2]; congr 1
      have hor := or_lt_two_pow (finsetToMask_lt Y) (finsetToMask_lt Z)
      rw [min_eq_right (le_trans (Nat.le_of_lt hor) hPm), ← finsetToMask_maskToFinset hor,
        maskToFinset_or, maskToFinset_finsetToMask, maskToFinset_finsetToMask]
  | @ax_func_pull_concept c r d ic id jr x y R S Z e hax hc hr hd _ hrR _ _ hrS _ _ heZ
      ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨hxO, hcx⟩ := ih1; obtain ⟨hyO, _, hR⟩ := ih2; obtain ⟨_, hdy⟩ := ih3
    obtain ⟨_, _, hS⟩ := ih4; obtain ⟨_, hdZ⟩ := ih5
    refine ⟨hyO, hcl_con (encodeSatNode_lt hPm hyO) ?_⟩
    dsimp only [satStepCon_def]
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨.func _ _ _, hax, ?_⟩
    have hic := cIdx_eq_some_iff_idxOf?.mp ⟨_, hc⟩
    have hjr := rIdx_eq_some_iff_idxOf?.mp ⟨_, hr⟩
    have hid := cIdx_eq_some_iff_idxOf?.mp ⟨_, hd⟩
    simp only [hic, hjr, hid, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range]
    left
    refine ⟨hdy, encodeSatNode OList _, encodeSatNode_lt hPm hxO,
      ⟨hcx, finsetToMask _, by rw [htwoN]; exact finsetToMask_lt _, ?_, hR⟩,
      finsetToMask _, by rw [htwoN]; exact finsetToMask_lt _, ?_,
      finsetToMask _, by rw [htwoM]; exact finsetToMask_lt _, ⟨?_, hS⟩, hdZ⟩
    · rw [satInvTbl_getD T _, maskBit_eq_testBit, testBit_finsetToMask]; simp [hrR]
    · rw [maskBit_eq_testBit, testBit_finsetToMask]; simp [hrS]
    · rw [maskBit_eq_testBit, testBit_finsetToMask]; simp [heZ]
  | @ax_func_pull_roles c r d ic id jr x y R S Z hax hc hr hd _ hrR _ _ hrS _ _
      ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨hxO, hcx⟩ := ih1; obtain ⟨hyO, _, hR⟩ := ih2; obtain ⟨_, hdy⟩ := ih3
    obtain ⟨_, _, hS⟩ := ih4; obtain ⟨_, hdZ⟩ := ih5
    refine ⟨hyO, hxO, hcl_rls (by rw [htwoN]; exact finsetToMask_lt _)
      (encodeSatNode_lt hPm hyO) (encodeSatNode_lt hPm hxO) ?_⟩
    dsimp only [satStepRls_def]
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨.func _ _ _, hax, ?_⟩
    have hic := cIdx_eq_some_iff_idxOf?.mp ⟨_, hc⟩
    have hjr := rIdx_eq_some_iff_idxOf?.mp ⟨_, hr⟩
    have hid := cIdx_eq_some_iff_idxOf?.mp ⟨_, hd⟩
    simp only [hic, hjr, hid, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range,
      beq_iff_eq]
    right
    refine ⟨⟨hcx, hdy⟩, finsetToMask R, by rw [htwoN]; exact finsetToMask_lt R, ⟨?_, hR⟩,
      finsetToMask S, by rw [htwoN]; exact finsetToMask_lt S, ⟨?_, ?_⟩,
      finsetToMask Z, by rw [htwoM]; exact finsetToMask_lt Z, hS, hdZ⟩
    · rw [satInvTbl_getD T _, maskBit_eq_testBit, testBit_finsetToMask]; simp [hrR]
    · rw [maskBit_eq_testBit, testBit_finsetToMask]; simp [hrS]
    · rw [satInvMaskTbl_getD hwf hPn (finsetToMask_lt S), maskToFinset_finsetToMask]
      have hor := or_lt_two_pow (finsetToMask_lt R) (finsetToMask_lt (T.invFinset S))
      rw [min_eq_right (le_trans (Nat.le_of_lt hor) hPn), ← finsetToMask_maskToFinset hor,
        maskToFinset_or, maskToFinset_finsetToMask, maskToFinset_finsetToMask]
  | ax_func_named hax hc hr hd _ _ _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨hyO, hdy⟩ := ih1; obtain ⟨_, hxO, hyx⟩ := ih2
    obtain ⟨_, hcx⟩ := ih3; obtain ⟨_, hnx⟩ := ih4
    refine ⟨hyO, hcl_nam (encodeSatNode_lt hPm hyO) ?_⟩
    dsimp only [satStepNam_def]
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨.func _ _ _, hax, ?_⟩
    have hic := cIdx_eq_some_iff_idxOf?.mp ⟨_, hc⟩
    have hjr := rIdx_eq_some_iff_idxOf?.mp ⟨_, hr⟩
    have hid := cIdx_eq_some_iff_idxOf?.mp ⟨_, hd⟩
    simp only [hic, hjr, hid, Bool.and_eq_true, List.any_eq_true, List.mem_range]
    refine ⟨hdy, encodeSatNode OList _, encodeSatNode_lt hPm hxO, ⟨?_, hcx⟩, hnx⟩
    rwa [satInvTbl_getD T _]
  | @ax_func_named_role c r d ic id jr x y R Z js hax hc hr hd _ hrR _ _ _ _ _ hjs
      ih1 ih2 ih3 ih4 ih5 ih6 =>
    obtain ⟨hxO, hcx⟩ := ih1; obtain ⟨_, _, hR⟩ := ih2; obtain ⟨_, hdZ⟩ := ih3
    obtain ⟨_, hyO, hxy⟩ := ih4; obtain ⟨_, hdy⟩ := ih5; obtain ⟨_, hny⟩ := ih6
    refine ⟨hxO, hyO, hcl_rol (encodeSatNode_lt hPm hxO) (encodeSatNode_lt hPm hyO) ?_⟩
    dsimp only [satStepRol_def]
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨.func _ _ _, hax, ?_⟩
    have hic := cIdx_eq_some_iff_idxOf?.mp ⟨_, hc⟩
    have hjr := rIdx_eq_some_iff_idxOf?.mp ⟨_, hr⟩
    have hid := cIdx_eq_some_iff_idxOf?.mp ⟨_, hd⟩
    simp only [hic, hjr, hid, Bool.and_eq_true, List.any_eq_true, List.mem_range]
    refine ⟨⟨⟨⟨hcx, hxy⟩, hdy⟩, hny⟩, finsetToMask _, by rw [htwoN]; exact finsetToMask_lt _,
      ⟨?_, ?_⟩, finsetToMask _, by rw [htwoM]; exact finsetToMask_lt _, hR, hdZ⟩
    · rw [maskBit_eq_testBit, testBit_finsetToMask]; simp [hrR]
    · rw [maskBit_eq_testBit, testBit_finsetToMask]; simp [hjs]
  | @ax_func_named_concept c r d ic id jr x y R Z e hax hc hr hd _ hrR _ _ _ _ _ heZ
      ih1 ih2 ih3 ih4 ih5 ih6 =>
    obtain ⟨hxO, hcx⟩ := ih1; obtain ⟨_, _, hR⟩ := ih2; obtain ⟨_, hdZ⟩ := ih3
    obtain ⟨_, hyO, hxy⟩ := ih4; obtain ⟨_, hdy⟩ := ih5; obtain ⟨_, hny⟩ := ih6
    refine ⟨hyO, hcl_con (encodeSatNode_lt hPm hyO) ?_⟩
    dsimp only [satStepCon_def]
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨.func _ _ _, hax, ?_⟩
    have hic := cIdx_eq_some_iff_idxOf?.mp ⟨_, hc⟩
    have hjr := rIdx_eq_some_iff_idxOf?.mp ⟨_, hr⟩
    have hid := cIdx_eq_some_iff_idxOf?.mp ⟨_, hd⟩
    simp only [hic, hjr, hid, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range]
    right
    refine ⟨⟨hdy, hny⟩, encodeSatNode OList _, encodeSatNode_lt hPm hxO, ⟨hcx, hxy⟩,
      finsetToMask _, by rw [htwoN]; exact finsetToMask_lt _, ?_,
      finsetToMask _, by rw [htwoM]; exact finsetToMask_lt _, ⟨?_, hR⟩, hdZ⟩
    · rw [maskBit_eq_testBit, testBit_finsetToMask]; simp [hrR]
    · rw [maskBit_eq_testBit, testBit_finsetToMask]; simp [heZ]
  | ax_func_parent_eq hax hc hr hd _ hrR _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    obtain ⟨hqO, hxO, hR⟩ := ih1; obtain ⟨_, hcx⟩ := ih2; obtain ⟨_, hdq⟩ := ih3
    obtain ⟨_, hzO, hxz⟩ := ih4; obtain ⟨_, hdz⟩ := ih5; obtain ⟨_, hnz⟩ := ih6
    refine ⟨hqO, hzO, hcl_eq (encodeSatNode_lt hPm hqO) (encodeSatNode_lt hPm hzO) ?_⟩
    dsimp only [satStepEq_def]
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨.func _ _ _, hax, ?_⟩
    have hic := cIdx_eq_some_iff_idxOf?.mp ⟨_, hc⟩
    have hjr := rIdx_eq_some_iff_idxOf?.mp ⟨_, hr⟩
    have hid := cIdx_eq_some_iff_idxOf?.mp ⟨_, hd⟩
    simp only [hic, hjr, hid, Bool.and_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true]
    refine ⟨⟨⟨hdq, hdz⟩, hnz⟩, encodeSatNode OList _, encodeSatNode_lt hPm hxO, ⟨hcx, hxz⟩,
      Or.inr ⟨finsetToMask _, by rw [htwoN]; exact finsetToMask_lt _, ?_, hR⟩⟩
    rw [satInvTbl_getD T _, maskBit_eq_testBit, testBit_finsetToMask]; simp [hrR]
  | ax_nomR hax hc _ ih =>
    obtain ⟨huO, hcu⟩ := ih
    have haL : _ ∈ OList := List.mem_toFinset.mp (hnomO (T.mem_nominals_of_nomR hax))
    obtain ⟨ia, hia, _, _, henca⟩ := hIndIdx haL
    refine ⟨haL, huO, hcl_eq (encodeSatNode_lt hPm haL) (encodeSatNode_lt hPm huO) ?_⟩
    dsimp only [satStepEq_def]
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨.nomR _ _, hax, ?_⟩
    have hic := cIdx_eq_some_iff_idxOf?.mp ⟨_, hc⟩
    simp [hic, hia, henca, hcu]
  | ax_nomL hax hc =>
    have haL : _ ∈ OList := List.mem_toFinset.mp (hnomO (T.mem_nominals_of_nomL hax))
    obtain ⟨ia, hia, _, _, henca⟩ := hIndIdx haL
    refine ⟨haL, hcl_con (encodeSatNode_lt hPm haL) ?_⟩
    dsimp only [satStepCon_def]
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨.nomL _ _, hax, ?_⟩
    have hic := cIdx_eq_some_iff_idxOf?.mp ⟨_, hc⟩
    simp [hia, hic, henca]

/-! ### Clean Public Equivalence Corollaries for `satClosureB` -/

theorem satClosureB_iff_bot {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ}
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T.concepts.length ≤ P) (hPn : 2 ^ T.roles.length ≤ P) :
    satGetBot (satClosureB T s OList P) = true ↔ SatFact T s OList.toFinset .bot :=
  ⟨fun h => (satIdxProp_bot T s OList P).mp
      (satClosureB_sound hwf hPm hPn 0
        (by dsimp only [satTotalBits_def, satOffRls_def]; omega) h),
   fun h => satClosureB_complete hwf hsO hnomO hPm hPn h⟩

theorem satClosureB_iff_named {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T.concepts.length ≤ P) (hPn : 2 ^ T.roles.length ≤ P)
    {u : ℕ} (hu : u < satU OList.length T.concepts.length P) :
    satGetNam (satU OList.length T.concepts.length P) (satClosureB T s OList P) u = true ↔
      SatFact T s OList.toFinset (.named (decodeSatNode OList T.concepts.length u)) :=
  ⟨fun h => (satIdxProp_nam T s OList P hu).mp
      (satClosureB_sound hwf hPm hPn (satOffNam _ + u)
        (by dsimp only [satTotalBits_def, satOffRls_def, satOffNam_def]; omega) h),
   fun h => by
     have hc := (satClosureB_complete hwf hsO hnomO hPm hPn h).2
     rwa [encodeSatNode_decodeSatNode hnodup hPm hu] at hc⟩

theorem satClosureB_iff_eq {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T.concepts.length ≤ P) (hPn : 2 ^ T.roles.length ≤ P)
    {u v : ℕ} (hu : u < satU OList.length T.concepts.length P)
    (hv : v < satU OList.length T.concepts.length P) :
    satGetEq (satU OList.length T.concepts.length P) (satClosureB T s OList P) u v = true ↔
      SatFact T s OList.toFinset
        (.eq (decodeSatNode OList T.concepts.length u)
          (decodeSatNode OList T.concepts.length v)) :=
  ⟨fun h => (satIdxProp_eq T s OList P hu hv).mp
      (satClosureB_sound hwf hPm hPn (satOffEq _ + u * _ + v)
        (by dsimp only [satTotalBits_def, satOffRls_def, satOffEq_def]; nlinarith) h),
   fun h => by
     have hc := (satClosureB_complete hwf hsO hnomO hPm hPn h).2.2
     rwa [encodeSatNode_decodeSatNode hnodup hPm hu,
       encodeSatNode_decodeSatNode hnodup hPm hv] at hc⟩

theorem satClosureB_iff_concept {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T.concepts.length ≤ P) (hPn : 2 ^ T.roles.length ≤ P)
    {i : Fin T.concepts.length} {u : ℕ}
    (hu : u < satU OList.length T.concepts.length P) :
    satGetCon (satU OList.length T.concepts.length P) (satClosureB T s OList P) i.1 u = true ↔
      SatFact T s OList.toFinset (.concept i (decodeSatNode OList T.concepts.length u)) :=
  ⟨fun h => (satIdxProp_con T s OList P hu).mp
      (satClosureB_sound hwf hPm hPn (satOffCon _ + i.1 * _ + u)
        (by dsimp only [satTotalBits_def, satOffRls_def, satOffCon_def]; nlinarith [i.2]) h),
   fun h => by
     have hc := (satClosureB_complete hwf hsO hnomO hPm hPn h).2
     rwa [encodeSatNode_decodeSatNode hnodup hPm hu] at hc⟩

theorem satClosureB_iff_role {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T.concepts.length ≤ P) (hPn : 2 ^ T.roles.length ≤ P)
    {j : Fin T.roles.length} {u v : ℕ}
    (hu : u < satU OList.length T.concepts.length P)
    (hv : v < satU OList.length T.concepts.length P) :
    satGetRol (satU OList.length T.concepts.length P) T.concepts.length
        (satClosureB T s OList P) j.1 u v = true ↔
      SatFact T s OList.toFinset
        (.role j (decodeSatNode OList T.concepts.length u)
          (decodeSatNode OList T.concepts.length v)) :=
  ⟨fun h => (satIdxProp_rol T s OList P hu hv).mp
      (satClosureB_sound hwf hPm hPn (satOffRol _ _ + (j.1 * _ + u) * _ + v)
        (by dsimp only [satTotalBits_def, satOffRls_def, satOffRol_def]; nlinarith [j.2]) h),
   fun h => by
     have hc := (satClosureB_complete hwf hsO hnomO hPm hPn h).2.2
     rwa [encodeSatNode_decodeSatNode hnodup hPm hu,
       encodeSatNode_decodeSatNode hnodup hPm hv] at hc⟩

theorem satClosureB_iff_roles {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T.concepts.length ≤ P) (hPn : 2 ^ T.roles.length ≤ P)
    {R u v : ℕ} (hR : R < 2 ^ T.roles.length)
    (hu : u < satU OList.length T.concepts.length P)
    (hv : v < satU OList.length T.concepts.length P) :
    satGetRls (satU OList.length T.concepts.length P) T.concepts.length T.roles.length
        (satClosureB T s OList P) R u v = true ↔
      SatFact T s OList.toFinset
        (.roles (maskToFinset T.roles.length R)
          (decodeSatNode OList T.concepts.length u)
          (decodeSatNode OList T.concepts.length v)) :=
  ⟨fun h => (satIdxProp_rls T s OList P hu hv).mp
      (satClosureB_sound hwf hPm hPn (satOffRls _ _ _ + (R * _ + u) * _ + v)
        (by
          dsimp only [satTotalBits_def, satOffRls_def, satTwoN_def]
          rw [min_eq_right hPn]
          nlinarith) h),
   fun h => by
     have hc := (satClosureB_complete hwf hsO hnomO hPm hPn h).2.2
     rwa [finsetToMask_maskToFinset hR, encodeSatNode_decodeSatNode hnodup hPm hu,
       encodeSatNode_decodeSatNode hnodup hPm hv] at hc⟩

end Papers.arxiv_2203_09361
