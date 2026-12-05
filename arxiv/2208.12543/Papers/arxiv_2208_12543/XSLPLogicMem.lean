module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2208_12543.XSLPLogicMemCore
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logic Characterization of `XSLP`: Direction `(2) ⇒ (1)` Correctness (`ForestFOMC sig → BinCSPTD`)

Proves `forestFOMCToBinCSPTD_mem_iff` and `forestFOMCToBinCSPTD_param_le`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM

public section

theorem forestFOMCToBinCSPTD_mem_iff {sig : RelSig} (hsig : IsForestBinarySig sig)
    (I : ForestFOMCInstance) :
    forestFOMCToBinCSPTD sig I ∈ BinCSPTD ↔ I ∈ ForestFOMC sig := by
  simp only [forestFOMCToBinCSPTD_eq]
  set A := I.struct
  set φ := I.sentence
  by_cases hvalid : checkForestShaped sig A = true ∧ checkGuidedValid sig φ = true
  · obtain ⟨hfsB, hgvB⟩ := hvalid
    have hF : A.IsForestShaped sig := (checkForestShaped_eq_true_iff sig A).1 hfsB
    have hV : φ.IsValidFor sig := (checkGuidedValid_eq_true_iff sig φ).1 hgvB
    simp only [hfsB, hgvB, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    set k := φ.blocks
    set toks := φ.matrix.toTokens
    by_cases hk0 : k = 0
    · simp only [hk0, beq_self_eq_true, ↓reduceIte]
      -- Evaluate `evalClosedSentence A toks` vs `φ.holds A`!
      have hev_closed : evalClosedSentence A toks = decide (φ.matrix.eval A (fun _ => 0)) := by
        simp only [evalClosedSentence_eq, evalToksRev_eq]
        set mask := ((List.range toks.length).map fun t =>
          match toks.getD t (Sum.inl 0) with
          | Sum.inr (Sum.inr (r, _)) => if decide ([] ∈ A.rels.getD r []) then 2 ^ t else 0
          | _ => 0).sum
        have hmask_eq : mask = ((List.range toks.length).map fun t =>
            if (match toks.getD t (Sum.inl 0) with
              | Sum.inr (Sum.inr (r, _)) => decide ([] ∈ A.rels.getD r [])
              | _ => false) then 2 ^ t else 0).sum := by
          refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
          cases toks.getD t (Sum.inl 0) with
          | inl _ => simp
          | inr s => cases s <;> simp
        have hspec := evalToksRevRange_spec A (fun _ => 0) mask φ.matrix 0 toks []
          (fun i _ => by simp [toks]) (fun i hi => by
            rw [Nat.zero_add, hmask_eq, testBit_sum_pow2 _ toks.length i]
            have hgv_tok := (List.all_eq_true.1 hgvB) (toks.getD i (Sum.inl 0))
              (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
            constructor
            · intro x y heq
              rw [heq] at hgv_tok
              simp only [Bool.and_eq_true, decide_eq_true_eq, show φ.blocks = 0 from hk0] at hgv_tok
              omega
            · intro r xs heq
              rw [heq] at hgv_tok
              have hxs0 : xs = [] := by
                cases xs with
                | nil => rfl
                | cons v _ =>
                  simp only [Bool.and_eq_true, List.all_cons, decide_eq_true_eq, k, hk0] at hgv_tok
                  omega
              subst hxs0
              have hi' : i < toks.length := hi
              have heq' : toks.getD i (Sum.inl 0) = Sum.inr (Sum.inr (r, [])) := heq
              simp only [hi', decide_true, Bool.true_and, heq', List.map_nil]
              rfl)
        change (evalToksRevRange toks mask 0 toks.length []).headD false = _
        rw [hspec]; rfl
      have hholds_iff : φ.holds A ↔ φ.matrix.eval A (fun _ => 0) := by
        simp [ForallGuidedSentence.holds_unfold_eq, k, hk0, evalPrenex_zero, guidedGuard_zero]
      cases hc : evalClosedSentence A toks
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hf : ¬ φ.matrix.eval A (fun _ => 0) := by
          rw [hc] at hev_closed; exact of_decide_eq_false hev_closed.symm
        exact ⟨fun h => False.elim (noBinCSPTD_not_mem h),
          fun ⟨_, _, hh⟩ => False.elim (hf (hholds_iff.1 hh))⟩
      · simp only [↓reduceIte]
        have ht : φ.matrix.eval A (fun _ => 0) := by
          rw [hc] at hev_closed; exact of_decide_eq_true hev_closed.symm
        exact ⟨fun _ => ⟨hF, hV, hholds_iff.2 ht⟩, fun _ => yesBinCSPTD_mem⟩
    · have hk_pos : 1 ≤ k := by omega
      have hkne : (k == 0) = false := beq_eq_false_iff_ne.2 hk0
      simp only [hkne, Bool.false_eq_true, ↓reduceIte]
      set U := A.univ
      by_cases hU0 : U.isEmpty = true
      · simp only [hU0, ↓reduceIte]
        have hUnil : U = [] := List.isEmpty_iff.1 hU0
        refine ⟨fun _ => ⟨hF, hV, ?_⟩, fun _ => yesBinCSPTD_mem⟩
        rw [ForallGuidedSentence.holds_iff_stepGuided]
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        change evalStepGuided A k φ.matrix k none (fun _ => 0)
        rw [hk']
        intro x hx; change x ∈ U at hx; rw [hUnil] at hx; exact False.elim (List.not_mem_nil hx)
      · have hU_ne : U ≠ [] := List.isEmpty_eq_false_iff.1 (Bool.eq_false_iff.2 hU0)
        have hn_pos : 0 < U.length := List.length_pos_of_ne_nil hU_ne
        have hU0f : U.isEmpty = false := Bool.eq_false_iff.2 hU0
        simp only [hU0f, Bool.false_eq_true, ↓reduceIte]
        set n := U.length
        set m := toks.length
        set pow2m := 2 ^ m
        have hpow_pos : 0 < pow2m := Nat.two_pow_pos m
        have hdiv_r : ∀ a b c, 0 < c → b < c → (a * c + b) / c = a := fun a b c hc hb => by
          rw [Nat.mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt hb, Nat.add_zero]
        have hmod_r : ∀ a b c, b < c → (a * c + b) % c = b := fun a b c hb => by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
        set uniqueV := ((List.range n).filter fun i =>
          firstIdxOf U (U.getD i 0) == i && decide (depthInStruct A (U.getD i 0) < k)).map
          fun i => U.getD i 0
        set parents := uniqueV.map fun u => (u, parentInStruct A u)
        set edges := uniqueV.flatMap fun u =>
          let du := depthInStruct A u
          (List.range du).map fun step => ((parentInStruct A)^[step + 1] u, u)
        set domains := (List.range (uniqueV.length * n * pow2m)).flatMap fun idx =>
          let uIdx := idx / (n * pow2m)
          let rem := idx % (n * pow2m)
          let yIdx := rem / pow2m
          let mask := rem % pow2m
          let u := uniqueV.getD uIdx 0
          let y := U.getD yIdx 0
          if domMaskOk A toks k (depthInStruct A u) u y mask then
            [(u, yIdx * pow2m + mask)]
          else []
        set constraints :=
          (List.range (uniqueV.length * k * n * pow2m * n * pow2m)).flatMap fun idx =>
            let mask2 := idx % pow2m
            let r1 := idx / pow2m
            let y2Idx := r1 % n
            let r2 := r1 / n
            let mask1 := r2 % pow2m
            let r3 := r2 / pow2m
            let y1Idx := r3 % n
            let r4 := r3 / n
            let step := r4 % k
            let uIdx := r4 / k
            let u2 := uniqueV.getD uIdx 0
            let d2 := depthInStruct A u2
            if step < d2 then
              let u1 := (parentInStruct A)^[step + 1] u2
              let d1 := d2 - (step + 1)
              let y1 := U.getD y1Idx 0
              let y2 := U.getD y2Idx 0
              if domMaskOk A toks k d1 u1 y1 mask1 &&
                 domMaskOk A toks k d2 u2 y2 mask2 &&
                 pairMaskOk A toks d1 u1 y1 mask1 d2 u2 y2 mask2 then
                [((u1, u2), (y1Idx * pow2m + mask1, y2Idx * pow2m + mask2))]
              else []
            else []
        set J : BinCSPTDInstance := ⟨⟨⟨uniqueV, edges⟩, domains, constraints⟩, ⟨parents, k⟩⟩
        -- Basic properties of `depthInStruct` and `parentInStruct` on `A`.
        have hdep_spec : ∀ u ∈ U, depthInStruct A u < n ∧
            A.holds 1 [(parentInStruct A)^[depthInStruct A u] u] ∧
            ∀ r < depthInStruct A u, ¬ A.holds 1 [(parentInStruct A)^[r] u] := by
          intro u hu
          have hfs := hfsB
          simp only [checkForestShaped_eq] at hfs
          simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
            decide_eq_true_eq] at hfs
          obtain ⟨r, hr, hrt⟩ := (hfs.2 u hu).2
          simp only [depthInStruct_eq]
          cases hf : (List.range n).find?
              (fun j => decide ([(parentInStruct A)^[j] u] ∈ A.rels.getD 1 [])) with
          | none =>
            exfalso; exact List.find?_eq_none.1 hf r (List.mem_range.2 hr) (decide_eq_true hrt)
          | some d =>
            dsimp only
            have hsd_b := List.find?_some hf
            have hsd : [(parentInStruct A)^[d] u] ∈ A.rels.getD 1 [] := of_decide_eq_true hsd_b
            refine ⟨List.mem_range.1 (List.mem_of_find?_eq_some hf), hsd, fun j hj hrtj => ?_⟩
            obtain ⟨_, r', _, hget, hbefore⟩ := List.find?_eq_some_iff_getElem.1 hf
            have hrd : r' = d := by simpa using hget
            subst hrd
            have hb := hbefore j hj
            simp [FinRelStruct.holds_eq] at hrtj; simp [hrtj] at hb
        have hdep_parent : ∀ {u}, u ∈ U → ¬ A.holds 1 [u] →
            depthInStruct A u = depthInStruct A (parentInStruct A u) + 1 := by
          intro u hu hnrt
          obtain ⟨hpU, _⟩ := (parentInStruct_spec hF hu).2 hnrt
          obtain ⟨_, hrtu, hminu⟩ := hdep_spec u hu
          obtain ⟨_, hrtp, hminp⟩ := hdep_spec _ hpU
          have hdu_pos : 0 < depthInStruct A u := by
            by_contra h0; have : depthInStruct A u = 0 := by omega
            rw [this] at hrtu; exact hnrt hrtu
          obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hdu_pos.ne'
          have h1 : A.holds 1 [(parentInStruct A)^[d] (parentInStruct A u)] := by
            rw [← Function.iterate_succ_apply, ← hd]; exact hrtu
          have hle1 : depthInStruct A (parentInStruct A u) ≤ d := by
            by_contra hgt; exact hminp d (by omega) h1
          have hle2 : d ≤ depthInStruct A (parentInStruct A u) := by
            by_contra hgt
            exact hminu (depthInStruct A (parentInStruct A u) + 1) (by omega)
              (by rw [Function.iterate_succ_apply]; exact hrtp)
          omega
        have hdep_iter : ∀ {u}, u ∈ U → ∀ s ≤ depthInStruct A u, (parentInStruct A)^[s] u ∈ U ∧
            depthInStruct A ((parentInStruct A)^[s] u) = depthInStruct A u - s := by
          intro u hu s hs
          induction s with
          | zero => simp [hu]
          | succ s ih =>
            obtain ⟨hmU, hmd⟩ := ih (by omega)
            have hnrt : ¬ A.holds 1 [(parentInStruct A)^[s] u] :=
              (hdep_spec u hu).2.2 s (by omega)
            rw [Function.iterate_succ_apply']
            have h1 := (parentInStruct_spec hF hmU).2 hnrt
            have h2 := hdep_parent hmU hnrt
            exact ⟨h1.1, by omega⟩
        have huniqV_iff : ∀ u, u ∈ uniqueV ↔ u ∈ U ∧ depthInStruct A u < k := by
          intro u
          simp only [uniqueV, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
            beq_iff_eq, decide_eq_true_eq]
          constructor
          · rintro ⟨i, ⟨hi, _, hdep⟩, rfl⟩
            exact ⟨by rw [List.getD_eq_getElem U 0 hi]; exact List.getElem_mem hi, hdep⟩
          · rintro ⟨hu, hdep⟩
            refine ⟨firstIdxOf U u, ⟨firstIdxOf_lt_iff.2 hu, ?_, ?_⟩, getD_firstIdxOf hu⟩
            · rw [getD_firstIdxOf hu]
            · rw [getD_firstIdxOf hu]; exact hdep
        have huniqV_nodup : uniqueV.Nodup := by
          rw [List.nodup_map_iff_inj_on (List.nodup_range.filter _)]
          intro i hi j hj heq
          simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hi hj
          rw [← hi.2.1, ← hj.2.1, heq]
        have hpar_eq : ∀ u ∈ uniqueV, J.forest.parentOf u = parentInStruct A u := by
          intro u hu
          simp only [J, ElimForestData.parentOf_eq, parents]
          cases hf : (uniqueV.map fun v => (v, parentInStruct A v)).find? (fun p => p.1 == u) with
          | none =>
            exfalso
            have := List.find?_eq_none.1 hf (u, parentInStruct A u)
              (List.mem_map.2 ⟨u, hu, rfl⟩)
            simp at this
          | some p =>
            obtain ⟨v, _, hv⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
            have hvu : p.1 = u := beq_iff_eq.1 (by simpa using List.find?_some hf)
            subst hv; dsimp only at hvu; subst hvu; rfl
        have hiter_eq : ∀ u ∈ uniqueV, ∀ s ≤ depthInStruct A u,
            (J.forest.parentOf)^[s] u = (parentInStruct A)^[s] u := by
          intro u hu s hs
          induction s with
          | zero => rfl
          | succ s ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
            obtain ⟨huU, hduk⟩ := (huniqV_iff u).1 hu
            obtain ⟨hsU, hsd⟩ := hdep_iter huU s (by omega)
            exact hpar_eq _ ((huniqV_iff _).2 ⟨hsU, by omega⟩)
        -- Prove `J.forest.IsValidFor J.csp.graph`!
        have hJF : J.forest.IsValidFor J.csp.graph := by
          refine ⟨fun v hv => ?_, fun v hv => ?_, fun u hu v hv hadj => ?_⟩
          · rw [hpar_eq v hv]
            obtain ⟨hvU, hdk⟩ := (huniqV_iff v).1 hv
            by_cases hrt : A.holds 1 [v]
            · rw [(parentInStruct_spec hF hvU).1 hrt]; exact hv
            · obtain ⟨hpU, _⟩ := (parentInStruct_spec hF hvU).2 hrt
              have hdp := hdep_parent hvU hrt
              exact (huniqV_iff _).2 ⟨hpU, by omega⟩
          · obtain ⟨hvU, hdk⟩ := (huniqV_iff v).1 hv
            refine ⟨depthInStruct A v, hdk, ?_⟩
            rw [hiter_eq v hv _ le_rfl]
            obtain ⟨hrU, hrd⟩ := hdep_iter hvU _ le_rfl
            have hrV : (parentInStruct A)^[depthInStruct A v] v ∈ uniqueV :=
              (huniqV_iff _).2 ⟨hrU, by omega⟩
            rw [hpar_eq _ hrV]
            exact (parentInStruct_spec hF hrU).1 (hdep_spec v hvU).2.1
          · rw [Graph.toSimpleGraph_adj] at hadj
            rcases hadj.2 with h1 | h2
            · simp only [J, edges, List.mem_flatMap, List.mem_map, List.mem_range,
                Prod.mk.injEq] at h1
              obtain ⟨w, hw, step, hstep, hpu, rfl⟩ := h1
              left
              refine ⟨step + 1, ?_⟩
              rw [hiter_eq w hw (step + 1) (by omega), hpu]
            · simp only [J, edges, List.mem_flatMap, List.mem_map, List.mem_range,
                Prod.mk.injEq] at h2
              obtain ⟨w, hw, step, hstep, hpu, rfl⟩ := h2
              right
              refine ⟨step + 1, ?_⟩
              rw [hiter_eq w hw (step + 1) (by omega), hpu]
        -- Helper characterization of `domains` and `constraints`.
        have hdom_iff : ∀ u v, (u, v) ∈ domains ↔
            u ∈ uniqueV ∧ ∃ yIdx < n, ∃ mask < pow2m, v = yIdx * pow2m + mask ∧
              domMaskOk A toks k (depthInStruct A u) u (U.getD yIdx 0) mask = true := by
          intro u v
          simp only [domains, List.mem_flatMap, List.mem_range]
          constructor
          · rintro ⟨idx, hidx, hif⟩
            split_ifs at hif with hok
            · simp only [List.mem_singleton, Prod.mk.injEq] at hif
              obtain ⟨rfl, rfl⟩ := hif
              have huIdx : idx / (n * pow2m) < uniqueV.length := by
                rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hn_pos hpow_pos)]
                simpa [Nat.mul_assoc] using hidx
              have hyIdx : idx % (n * pow2m) / pow2m < n := by
                rw [Nat.div_lt_iff_lt_mul hpow_pos]
                exact Nat.mod_lt _ (Nat.mul_pos hn_pos hpow_pos)
              have hmask : idx % (n * pow2m) % pow2m < pow2m := Nat.mod_lt _ hpow_pos
              refine ⟨by rw [List.getD_eq_getElem _ 0 huIdx]; exact List.getElem_mem huIdx,
                _, hyIdx, _, hmask, rfl, hok⟩
            · exact False.elim (List.not_mem_nil hif)
          · rintro ⟨hu, yIdx, hy, mask, hmask, rfl, hok⟩
            obtain ⟨uIdx, huIdx, huEq⟩ := List.getElem_of_mem hu
            let idx := uIdx * (n * pow2m) + (yIdx * pow2m + mask)
            have hrem_lt : yIdx * pow2m + mask < n * pow2m := by
              have : (yIdx + 1) * pow2m ≤ n * pow2m := Nat.mul_le_mul_right _ hy
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            have hidx_lt : idx < uniqueV.length * n * pow2m := by
              rw [Nat.mul_assoc]
              have : (uIdx + 1) * (n * pow2m) ≤ uniqueV.length * (n * pow2m) :=
                Nat.mul_le_mul_right _ huIdx
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            have hdiv : idx / (n * pow2m) = uIdx :=
              hdiv_r uIdx _ (n * pow2m) (Nat.mul_pos hn_pos hpow_pos) hrem_lt
            have hmod : idx % (n * pow2m) = yIdx * pow2m + mask :=
              hmod_r uIdx _ (n * pow2m) hrem_lt
            have hy_eq : (yIdx * pow2m + mask) / pow2m = yIdx :=
              hdiv_r yIdx mask pow2m hpow_pos hmask
            have hm_eq : (yIdx * pow2m + mask) % pow2m = mask :=
              hmod_r yIdx mask pow2m hmask
            refine ⟨idx, hidx_lt, ?_⟩
            have hgu : uniqueV.getD uIdx 0 = u := by rw [List.getD_eq_getElem _ 0 huIdx, huEq]
            simp only [hdiv, hmod, hy_eq, hm_eq, hgu, hok, ↓reduceIte, List.mem_singleton]
        have hcon_iff : ∀ u1 u2 v1 v2, ((u1, u2), (v1, v2)) ∈ constraints ↔
            u2 ∈ uniqueV ∧ ∃ step < depthInStruct A u2, u1 = (parentInStruct A)^[step + 1] u2 ∧
              ∃ y1Idx < n, ∃ mask1 < pow2m, ∃ y2Idx < n, ∃ mask2 < pow2m,
                v1 = y1Idx * pow2m + mask1 ∧ v2 = y2Idx * pow2m + mask2 ∧
                domMaskOk A toks k (depthInStruct A u2 - (step + 1))
                  u1 (U.getD y1Idx 0) mask1 = true ∧
                domMaskOk A toks k (depthInStruct A u2) u2 (U.getD y2Idx 0) mask2 = true ∧
                pairMaskOk A toks (depthInStruct A u2 - (step + 1)) u1 (U.getD y1Idx 0) mask1
                  (depthInStruct A u2) u2 (U.getD y2Idx 0) mask2 = true := by
          intro u1 u2 v1 v2
          simp only [constraints, List.mem_flatMap, List.mem_range]
          constructor
          · rintro ⟨idx, hidx, hif⟩
            split_ifs at hif with hst hok
            · simp only [List.mem_singleton, Prod.mk.injEq, Bool.and_eq_true] at hif hok
              obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hif
              have huIdx : idx / pow2m / n / pow2m / n / k < uniqueV.length := by
                rw [Nat.div_lt_iff_lt_mul hk_pos, Nat.div_lt_iff_lt_mul hn_pos,
                  Nat.div_lt_iff_lt_mul hpow_pos, Nat.div_lt_iff_lt_mul hn_pos,
                  Nat.div_lt_iff_lt_mul hpow_pos]
                exact hidx
              refine ⟨by rw [List.getD_eq_getElem _ 0 huIdx]; exact List.getElem_mem huIdx,
                _, hst, rfl, _, Nat.mod_lt _ hn_pos, _, Nat.mod_lt _ hpow_pos,
                _, Nat.mod_lt _ hn_pos, _, Nat.mod_lt _ hpow_pos, rfl, rfl, hok.1.1, hok.1.2, hok.2⟩
            · exact False.elim (List.not_mem_nil hif)
            · exact False.elim (List.not_mem_nil hif)
          · rintro ⟨hu2, step, hst, rfl, y1Idx, hy1, mask1, hm1, y2Idx, hy2, mask2, hm2,
              rfl, rfl, hok1, hok2, hokp⟩
            obtain ⟨uIdx, huIdx, huEq⟩ := List.getElem_of_mem hu2
            have hst_k : step < k := lt_trans hst ((huniqV_iff u2).1 hu2).2
            let r4 := uIdx * k + step
            let r3 := r4 * n + y1Idx
            let r2 := r3 * pow2m + mask1
            let r1 := r2 * n + y2Idx
            let idx := r1 * pow2m + mask2
            have hr4_lt : r4 < uniqueV.length * k := by
              have : (uIdx + 1) * k ≤ uniqueV.length * k := Nat.mul_le_mul_right _ huIdx
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            have hr3_lt : r3 < uniqueV.length * k * n := by
              have : (r4 + 1) * n ≤ uniqueV.length * k * n := Nat.mul_le_mul_right _ hr4_lt
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            have hr2_lt : r2 < uniqueV.length * k * n * pow2m := by
              have : (r3 + 1) * pow2m ≤ uniqueV.length * k * n * pow2m :=
                Nat.mul_le_mul_right _ hr3_lt
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            have hr1_lt : r1 < uniqueV.length * k * n * pow2m * n := by
              have : (r2 + 1) * n ≤ uniqueV.length * k * n * pow2m * n :=
                Nat.mul_le_mul_right _ hr2_lt
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            have hidx_lt : idx < uniqueV.length * k * n * pow2m * n * pow2m := by
              have : (r1 + 1) * pow2m ≤ uniqueV.length * k * n * pow2m * n * pow2m :=
                Nat.mul_le_mul_right _ hr1_lt
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            have hdm2 : idx % pow2m = mask2 := hmod_r r1 mask2 pow2m hm2
            have hr1_eq : idx / pow2m = r1 := hdiv_r r1 mask2 pow2m hpow_pos hm2
            have hy2_eq : r1 % n = y2Idx := hmod_r r2 y2Idx n hy2
            have hr2_eq : r1 / n = r2 := hdiv_r r2 y2Idx n hn_pos hy2
            have hm1_eq : r2 % pow2m = mask1 := hmod_r r3 mask1 pow2m hm1
            have hr3_eq : r2 / pow2m = r3 := hdiv_r r3 mask1 pow2m hpow_pos hm1
            have hy1_eq : r3 % n = y1Idx := hmod_r r4 y1Idx n hy1
            have hr4_eq : r3 / n = r4 := hdiv_r r4 y1Idx n hn_pos hy1
            have hst_eq : r4 % k = step := hmod_r uIdx step k hst_k
            have hu_eq : r4 / k = uIdx := hdiv_r uIdx step k hk_pos hst_k
            have hgu : uniqueV.getD uIdx 0 = u2 := by rw [List.getD_eq_getElem _ 0 huIdx, huEq]
            refine ⟨idx, hidx_lt, ?_⟩
            simp only [hdm2, hr1_eq, hy2_eq, hr2_eq, hm1_eq, hr3_eq, hy1_eq, hr4_eq, hst_eq, hu_eq,
              hgu, hst, hok1, hok2, hokp, Bool.and_self, ↓reduceIte, List.mem_singleton]
        -- Semantic equivalence `J ∈ BinCSPTD ↔ I ∈ ForestFOMC sig`!
        refine ⟨fun ⟨_, η, hηD, hηE⟩ => ⟨hF, hV, ?_⟩, fun ⟨_, _, hholds⟩ => ⟨hJF, ?_⟩⟩
        · -- `J ∈ BinCSPTD → φ.holds A`
          rw [ForallGuidedSentence.holds_iff_stepGuided]
          -- Helper: from `η`, decode `yOf u ∈ U` and `maskOf u < pow2m` for every `u ∈ uniqueV`.
          have hdec : ∀ u ∈ uniqueV, let yIdx := η u / pow2m
              let mask := η u % pow2m
              yIdx < n ∧ mask < pow2m ∧
              domMaskOk A toks k (depthInStruct A u) u (U.getD yIdx 0) mask = true := by
            intro u hu
            obtain ⟨_, yIdx, hy, mask, hmask, heq, hok⟩ := (hdom_iff u (η u)).1 (hηD u hu)
            have hd : η u / pow2m = yIdx := by rw [heq]; exact hdiv_r yIdx mask pow2m hpow_pos hmask
            have hm : η u % pow2m = mask := by rw [heq]; exact hmod_r yIdx mask pow2m hmask
            exact ⟨hd ▸ hy, hm ▸ hmask, by simpa [hd, hm] using hok⟩
          -- For any ancestor-descendant pair `u1 = parent^[step+1] u2` in `uniqueV`, `pairMaskOk`
          -- holds!
          have hpair_ok : ∀ u2 ∈ uniqueV, ∀ step < depthInStruct A u2,
              let u1 := (parentInStruct A)^[step + 1] u2
              pairMaskOk A toks (depthInStruct A u2 - (step + 1)) u1
                (U.getD (η u1 / pow2m) 0) (η u1 % pow2m)
                (depthInStruct A u2) u2 (U.getD (η u2 / pow2m) 0) (η u2 % pow2m) = true := by
            intro u2 hu2 step hst
            set u1 := (parentInStruct A)^[step + 1] u2
            obtain ⟨hu2U, hdu2k⟩ := (huniqV_iff u2).1 hu2
            obtain ⟨hu1U, hdu1⟩ := hdep_iter hu2U (step + 1) (by omega)
            change u1 ∈ U at hu1U
            change depthInStruct A u1 = depthInStruct A u2 - (step + 1) at hdu1
            have hu1 : u1 ∈ uniqueV := (huniqV_iff u1).2 ⟨hu1U, by omega⟩
            have hne : u1 ≠ u2 := fun heq => by
              have : depthInStruct A u1 = depthInStruct A u2 := congrArg (depthInStruct A) heq
              omega
            have hadj : J.csp.graph.toSimpleGraph.Adj u1 u2 := by
              rw [Graph.toSimpleGraph_adj]
              refine ⟨hne, Or.inl ?_⟩
              simp only [J, edges, List.mem_flatMap, List.mem_map, List.mem_range]
              exact ⟨u2, hu2, step, hst, rfl⟩
            have hall := hηE u1 hu1 u2 hu2 hadj
            rcases hall with h1 | h2
            · obtain ⟨_, step', hst', hu1_eq, y1, hy1, m1, hm1, y2, hy2, m2, hm2,
                hv1, hv2, _, _, hpm⟩ := (hcon_iff u1 u2 (η u1) (η u2)).1 h1
              have hstep_eq : step' = step := by
                have h1' := (hdep_iter hu2U (step' + 1) (by omega)).2
                rw [← hu1_eq] at h1'; omega
              subst hstep_eq
              have hd1 : η u1 / pow2m = y1 := by rw [hv1]; exact hdiv_r y1 m1 pow2m hpow_pos hm1
              have hm1' : η u1 % pow2m = m1 := by rw [hv1]; exact hmod_r y1 m1 pow2m hm1
              have hd2 : η u2 / pow2m = y2 := by rw [hv2]; exact hdiv_r y2 m2 pow2m hpow_pos hm2
              have hm2' : η u2 % pow2m = m2 := by rw [hv2]; exact hmod_r y2 m2 pow2m hm2
              simpa [hd1, hm1', hd2, hm2'] using hpm
            · obtain ⟨_, step', hst', hu2_eq, _⟩ := (hcon_iff u2 u1 (η u2) (η u1)).1 h2
              have h1' := (hdep_iter hu1U (step' + 1) (by omega)).2
              rw [← hu2_eq] at h1'; omega
          -- Prove `evalStepGuided` by induction on remaining blocks `rem`, maintaining exact mask!
          have hgame : ∀ (rem : ℕ), rem ≤ k → ∀ (prev : Option ℕ) (val : ℕ → ℕ),
              (prev = none ↔ rem = k) →
              (∀ p, prev = some p → p ∈ uniqueV ∧ depthInStruct A p + 1 = k - rem ∧
                (∀ i < k - rem, val (2 * i) = (parentInStruct A)^[k - rem - 1 - i] p ∧
                  val (2 * i + 1) = U.getD (η (val (2 * i)) / pow2m) 0) ∧
                (∀ t < m, let tok := toks.getD t (Sum.inl 0)
                  tokMaxLevel tok < k - rem →
                  (∀ x y, tok = .inr (.inl (x, y)) →
                    (η p % pow2m).testBit t = decide (val x = val y)) ∧
                  (∀ r xs, tok = .inr (.inr (r, xs)) →
                    (η p % pow2m).testBit t = decide (A.holds r (xs.map val))))) →
              evalStepGuided A k φ.matrix rem prev val := by
            intro rem
            induction rem with
            | zero =>
              intro _ prev val hiff hinv
              cases prev with
              | none => exact False.elim (hk0 (hiff.1 rfl).symm)
              | some p =>
                obtain ⟨hpV, hdp, _, hmask_exact⟩ := hinv p rfl
                have hdk : depthInStruct A p + 1 = k := by simpa using hdp
                have hok := (hdec p hpV).2.2
                simp only [domMaskOk_eq] at hok
                simp only [Bool.and_eq_true, hdk, beq_self_eq_true, ↓reduceIte] at hok
                have hev_true : evalToksRev toks (η p % pow2m) = true := hok.2
                -- Every atom of `φ.matrix` has `tokMaxLevel < k`!
                have hspec := evalToksRevRange_spec A val (η p % pow2m) φ.matrix 0 toks []
                  (fun i _ => by simp [toks]) (fun i hi => by
                    rw [Nat.zero_add]
                    have hml : tokMaxLevel (toks.getD i (Sum.inl 0)) < k := by
                      have hvars : ∀ v ∈ tokVars (toks.getD i (Sum.inl 0)), v < 2 * k := by
                        have hall := List.all_eq_true.1 hgvB
                        have hti := hall (toks.getD i (Sum.inl 0))
                          (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
                        cases h : toks.getD i (Sum.inl 0) with
                        | inl _ => simp [tokVars_inl]
                        | inr s =>
                          cases s with
                          | inl q =>
                            rcases q with ⟨a, b⟩
                            rw [h] at hti
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hti
                            intro v hv; simp only [tokVars_eq, List.mem_cons, List.not_mem_nil,
                              or_false] at hv
                            rcases hv with rfl | rfl <;> [exact hti.1; exact hti.2]
                          | inr q =>
                            rw [h] at hti
                            simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hti
                            intro v hv; exact hti.2 v hv
                      simp only [tokMaxLevel_eq]
                      suffices ∀ (l : List ℕ) (acc : ℕ), acc < k → (∀ v ∈ l, v < 2 * k) →
                          l.foldl (fun a v => max a (v / 2)) acc < k from
                        this _ 0 hk_pos hvars
                      intro l; induction l with
                      | nil => intro acc hacc _; exact hacc
                      | cons v vs ihv =>
                        intro acc hacc hvs; simp only [List.foldl_cons]
                        exact ihv _ (Nat.max_lt.2 ⟨hacc, by
                          have := hvs v List.mem_cons_self; omega⟩)
                          fun w hw => hvs w (List.mem_cons_of_mem _ hw)
                    exact hmask_exact i hi (by simpa using hml))
                simp only [evalToksRev_eq] at hev_true
                rw [hspec] at hev_true
                change φ.matrix.eval A val
                exact of_decide_eq_true hev_true
            | succ rem ih =>
              intro hle prev val hiff hinv x hx hguard
              set j := k - (rem + 1)
              have hj_lt : j < k := by omega
              -- Determine depth of `x` = `j` and `x ∈ uniqueV`!
              have hdx : depthInStruct A x = j := by
                cases prev with
                | none =>
                  have hjk : rem + 1 = k := hiff.1 rfl
                  have hj0 : j = 0 := by omega
                  have hrt : A.holds 1 [x] := hguard
                  by_contra hne
                  have hpos : 0 < depthInStruct A x := by omega
                  exact (hdep_spec x hx).2.2 0 hpos hrt
                | some p =>
                  obtain ⟨hpV, hdp, _, _⟩ := hinv p rfl
                  have hpU := ((huniqV_iff p).1 hpV).1
                  have hparx : parentInStruct A x = p := by
                    rcases hF.2.1 x hx with ⟨_, hnop⟩ | ⟨_, q, hqU, hqr, huniq⟩
                    · exact False.elim (hnop p hpU hguard)
                    · have h1 := huniq p hpU hguard
                      simp only [parentInStruct_eq]
                      cases hf : U.find? (fun z => decide ([z, x] ∈ A.rels.getD 0 [])) with
                      | none => exfalso; exact List.find?_eq_none.1 hf p hpU (decide_eq_true hguard)
                      | some z =>
                        have hsz_b := List.find?_some hf
                        have hsz : [z, x] ∈ A.rels.getD 0 [] := of_decide_eq_true hsz_b
                        have h2 := huniq z (List.mem_of_find?_eq_some hf) hsz
                        dsimp only; omega
                  have hnrt : ¬ A.holds 1 [x] := by
                    rcases hF.2.1 x hx with ⟨_, hnop⟩ | ⟨hnrt, _⟩
                    · exact False.elim (hnop p hpU hguard)
                    · exact hnrt
                  have h1 := hdep_parent hx hnrt
                  rw [hparx] at h1; omega
              have hxV : x ∈ uniqueV := (huniqV_iff x).2 ⟨hx, by omega⟩
              obtain ⟨hyIdx, hmask, hdom_x⟩ := hdec x hxV
              set y := U.getD (η x / pow2m) 0
              have hyU : y ∈ U := by
                dsimp only [y]; rw [List.getD_eq_getElem U 0 hyIdx]; exact List.getElem_mem hyIdx
              set val' := Function.update (Function.update val (2 * j) x) (2 * j + 1) y
              refine ⟨y, hyU, ih (by omega) (some x) val' (by simp; omega) fun q hq => ?_⟩
              injection hq with hqx; subst hqx
              have hsub : k - rem = j + 1 := by omega
              have hval'_j0 : val' (2 * j) = x := by simp [val']
              have hval'_j1 : val' (2 * j + 1) = y := by simp [val']
              have hval'_lt : ∀ i < j, val' (2 * i) = val (2 * i) ∧
                  val' (2 * i + 1) = val (2 * i + 1) := fun i hi => by
                simp only [val']
                exact ⟨by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
                  by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩
              have hpar_eq_p : ∀ p, prev = some p → parentInStruct A x = p := fun p hp => by
                subst hp
                obtain ⟨hpV, _, _, _⟩ := hinv p rfl
                have hpU := ((huniqV_iff p).1 hpV).1
                rcases hF.2.1 x hx with ⟨_, hnop⟩ | ⟨_, q, _, _, huniq⟩
                · exact False.elim (hnop p hpU hguard)
                · have h1 := huniq p hpU hguard
                  simp only [parentInStruct_eq]
                  cases hf : U.find? (fun z => decide ([z, x] ∈ A.rels.getD 0 [])) with
                  | none => exfalso; exact List.find?_eq_none.1 hf p hpU (decide_eq_true hguard)
                  | some z =>
                    have hsz_b := List.find?_some hf
                    have hsz : [z, x] ∈ A.rels.getD 0 [] := of_decide_eq_true hsz_b
                    have h2 := huniq z (List.mem_of_find?_eq_some hf) hsz
                    dsimp only; omega
              have hval_chain : ∀ i < j + 1, val' (2 * i) = (parentInStruct A)^[j - i] x ∧
                  val' (2 * i + 1) = U.getD (η (val' (2 * i)) / pow2m) 0 := by
                intro i hi
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hlt | rfl
                · cases hprev : prev with
                  | none =>
                    have : rem + 1 = k := hiff.1 hprev; omega
                  | some p =>
                    obtain ⟨_, _, hprev_c, _⟩ := hinv p hprev
                    obtain ⟨hc1, hc2⟩ := hprev_c i hlt
                    have hfst : val' (2 * i) = (parentInStruct A)^[j - i] x := by
                      rw [(hval'_lt i hlt).1, hc1, ← hpar_eq_p p hprev,
                        ← Function.iterate_succ_apply, show (j - 1 - i).succ = j - i by omega]
                    exact ⟨hfst, by rw [(hval'_lt i hlt).2, hc2, (hval'_lt i hlt).1]⟩
                · rw [hval'_j0, hval'_j1, Nat.sub_self]; exact ⟨rfl, rfl⟩
              refine ⟨hxV, by omega, by simpa [hsub] using hval_chain, fun t ht hml => ?_⟩
              set tok := toks.getD t (Sum.inl 0)
              have hml_le : tokMaxLevel tok ≤ j := by omega
              have hlen2 := tokVars_length_le_two hsig.1 hV ht
              have hdom_t := (List.all_eq_true.1 (Bool.and_eq_true_iff.1 hdom_x).1) t
                (List.mem_range.2 ht)
              by_cases htok_inr : ∃ s, tok = .inr s
              · obtain ⟨s, hs⟩ := htok_inr
                have hs' : toks.getD t (Sum.inl 0) = .inr s := hs
                by_cases hml_lt : tokMaxLevel tok < j
                · -- Strictly below `j`: inherit from ancestor at depth `j - 1` (i.e. `p`)!
                  cases hprev : prev with
                  | none =>
                    have : rem + 1 = k := hiff.1 hprev; omega
                  | some p =>
                    obtain ⟨_, _, _, hprev_m⟩ := hinv p hprev
                    have hstep_ok := hpair_ok x hxV 0 (by omega)
                    have hpm_t := (List.all_eq_true.1 hstep_ok) t (List.mem_range.2 ht)
                    dsimp only at hpm_t
                    rw [hdx, Function.iterate_one, hpar_eq_p p hprev, hs'] at hpm_t
                    have hle_j1 : tokMaxLevel (.inr s) ≤ j - 1 := by rw [← hs]; omega
                    simp only [hle_j1, ↓reduceIte, beq_iff_eq] at hpm_t
                    rw [hpm_t]
                    obtain ⟨hm_eq, hm_rel⟩ := hprev_m t ht (by omega)
                    -- Variables in `tok` all have `v / 2 ≤ tokMaxLevel tok < j`, so `val'` agrees
                    -- with `val`!
                    have hvars_lt : ∀ v ∈ tokVars tok, v / 2 < j := by
                      intro v hv
                      have hle_m : v / 2 ≤ tokMaxLevel tok := by
                        simp only [tokMaxLevel_eq]
                        suffices ∀ (l : List ℕ) (acc : ℕ),
                            v ∈ l → v / 2 ≤ l.foldl (fun a w => max a (w / 2)) acc from
                          this _ 0 hv
                        intro l; induction l with
                        | nil => intro _ h; exact False.elim (List.not_mem_nil h)
                        | cons w ws ihw =>
                          intro acc hmem
                          rcases List.mem_cons.1 hmem with rfl | hmem'
                          · have hmono : ∀ (l' : List ℕ) (a : ℕ),
                                a ≤ l'.foldl (fun b z => max b (z / 2)) a := by
                              intro l'; induction l' with
                              | nil => intro _; exact le_rfl
                              | cons z zs ihz =>
                                intro a; simp only [List.foldl_cons]
                                exact le_trans (Nat.le_max_left _ _) (ihz _)
                            simp only [List.foldl_cons]
                            exact le_trans (Nat.le_max_right _ _) (hmono ws _)
                          · simp only [List.foldl_cons]; exact ihw _ hmem'
                      omega
                    have hagree : ∀ v ∈ tokVars tok, val' v = val v := fun v hv => by
                      have := hvars_lt v hv
                      simp only [val']
                      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                    constructor
                    · intro a b htok'
                      rw [hagree a (by rw [htok']; simp [tokVars_eq]),
                        hagree b (by rw [htok']; simp [tokVars_eq])]
                      exact hm_eq a b htok'
                    · intro r xs htok'
                      have hmap : xs.map val' = xs.map val :=
                        List.map_congr_left fun v hv => hagree v (by rw [htok']; exact hv)
                      rw [hmap]; exact hm_rel r xs htok'
                · -- `tokMaxLevel tok = j`!
                  have hml_eq : tokMaxLevel tok = j := by omega
                  by_cases hemp : (tokVars tok).isEmpty = true
                  · -- 0-ary relation at `j = 0`!
                    have hvars_nil : tokVars tok = [] := List.isEmpty_iff.1 hemp
                    have hj0 : j = 0 := by
                      rw [← hml_eq]; simp only [tokMaxLevel_eq]; rw [hvars_nil]; rfl
                    dsimp only at hdom_t
                    rw [hdx, hs'] at hdom_t
                    have hngt : ¬ tokMaxLevel (.inr s) > j := by rw [← hs]; omega
                    have hemp' : (tokVars (.inr s)).isEmpty = true := by rw [← hs]; exact hemp
                    simp only [hngt, ↓reduceIte] at hdom_t
                    simp only [hemp', hj0, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                      beq_iff_eq] at hdom_t
                    rw [hdom_t, ← hs]
                    have hev := evalAtom2_eq_of_levels (A := A) (val := val')
                      (i := 0) (j := 0)
                      (fun v hv => by rw [hvars_nil] at hv; exact False.elim (List.not_mem_nil hv))
                      ⟨by simpa [hj0] using hval'_j0, by simpa [hj0] using hval'_j1⟩
                      ⟨by simpa [hj0] using hval'_j0, by simpa [hj0] using hval'_j1⟩
                    exact hev
                  · -- Nonempty `tokVars tok`! Either `tokMinLevel = j` (unary) or `< j` (binary)!
                    have hne_emp : (tokVars tok).isEmpty = false := Bool.eq_false_iff.2 hemp
                    set i := tokMinLevel tok
                    have hi_le : i ≤ j := by
                      rw [← hml_eq]; exact tokMinLevel_le_maxLevel
                    by_cases hij : i = j
                    · -- Same-level atom verified by `domMaskOk` at `x`!
                      dsimp only at hdom_t
                      rw [hdx, hs'] at hdom_t
                      have hngt : ¬ tokMaxLevel (.inr s) > j := by rw [← hs]; omega
                      have hemp' : (tokVars (.inr s)).isEmpty = false := by rw [← hs]; exact hne_emp
                      have hml' : tokMaxLevel (.inr s) = j := by rw [← hs]; exact hml_eq
                      have hmn' : tokMinLevel (.inr s) = j := by rw [← hs]; exact hij
                      simp only [hngt, ↓reduceIte] at hdom_t
                      simp only [hemp', Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                        Bool.not_false, hml', hmn', beq_self_eq_true, Bool.and_self,
                        beq_iff_eq] at hdom_t
                      rw [hdom_t, ← hs]
                      have hev := evalAtom2_eq_of_levels (A := A) (val := val')
                        (i := j) (j := j)
                        (fun v hv => by
                          rcases tokLevels_two hlen2 v hv with h1 | h2
                          · left; rw [h1]; exact hij
                          · right; rw [h2]; exact hml_eq)
                        ⟨hval'_j0, hval'_j1⟩ ⟨hval'_j0, hval'_j1⟩
                      exact hev
                    · -- Cross-level atom spanning `i < j`: verified by `pairMaskOk` on `u_i`!
                      have hi_lt : i < j := by omega
                      have hstep_ok := hpair_ok x hxV (j - 1 - i) (by omega)
                      have hpm_t := (List.all_eq_true.1 hstep_ok) t (List.mem_range.2 ht)
                      dsimp only at hpm_t
                      rw [hdx, hs'] at hpm_t
                      have hsub_i : j - (j - 1 - i + 1) = i := by omega
                      have hsub_step : j - 1 - i + 1 = j - i := by omega
                      rw [hsub_i, hsub_step] at hpm_t
                      have hnle : ¬ tokMaxLevel (.inr s) ≤ i := by rw [← hs]; omega
                      have hemp' : (tokVars (.inr s)).isEmpty = false := by rw [← hs]; exact hne_emp
                      have hml' : tokMaxLevel (.inr s) = j := by rw [← hs]; exact hml_eq
                      have hmn' : tokMinLevel (.inr s) = i := by rw [← hs]
                      simp only [hnle, ↓reduceIte] at hpm_t
                      simp only [hemp', Bool.not_false, hmn', hml', beq_self_eq_true,
                        Bool.and_self, ↓reduceIte, beq_iff_eq] at hpm_t
                      rw [hpm_t, ← hs]
                      obtain ⟨hvi0, hvi1⟩ := hval_chain i (by omega)
                      have hev := evalAtom2_eq_of_levels (A := A) (val := val')
                        (i := i) (j := j)
                        (fun v hv => by
                          rcases tokLevels_two hlen2 v hv with h1 | h2
                          · exact Or.inl h1
                          · exact Or.inr (h2.trans hml_eq))
                        ⟨hvi0, by rw [hvi1, hvi0]⟩ ⟨hval'_j0, hval'_j1⟩
                      exact hev
              · -- `tok = .inl _`: both implications are vacuously true!
                cases h : tok with
                | inl _ => exact ⟨fun _ _ h' => (by cases h'), fun _ _ h' => (by cases h')⟩
                | inr s => exact False.elim (htok_inr ⟨s, h⟩)
          exact hgame k le_rfl none (fun _ => 0) ⟨fun _ => rfl, fun _ => rfl⟩
            (fun _ h => by cases h)
        · -- `φ.holds A → J.csp ∈ BinCSP`
          rw [ForallGuidedSentence.holds_iff_stepGuided] at hholds
          -- Extract Skolem function `skY : ℕ → ℕ` assigning each `u ∈ uniqueV` a valid index
          -- `yIdx(u) < n` by recursion on `depthInStruct A u`!
          classical
          -- Build `skY` and `skProof` by recursion on depth `d = 0..k-1`:
          -- For every `u ∈ uniqueV` at depth `d`, the unique root-to-`u` path defines a unique
          -- assignment `valOf u` on levels `0..d` such that `evalStepGuided` holds from `u`!
          have hskolem_u : ∃ (yIdxOf : ℕ → ℕ), (∀ u ∈ uniqueV, yIdxOf u < n) ∧
              ∀ u ∈ uniqueV, let d := depthInStruct A u
                let valOf : ℕ → ℕ := fun v =>
                  if v / 2 ≤ d then
                    let anc := (parentInStruct A)^[d - v / 2] u
                    if v % 2 = 0 then anc else U.getD (yIdxOf anc) 0
                  else 0
                evalStepGuided A k φ.matrix (k - (d + 1)) (some u) valOf := by
            -- Induct on `d_max = 0 .. k` building `yIdxOf` for all `u ∈ uniqueV` of depth `< d_max`
            suffices ∀ (dmax : ℕ), dmax ≤ k →
                ∃ yIdxOf : ℕ → ℕ, (∀ u ∈ uniqueV, depthInStruct A u < dmax → yIdxOf u < n) ∧
                  ∀ u ∈ uniqueV, depthInStruct A u < dmax →
                    let d := depthInStruct A u
                    let valOf : ℕ → ℕ := fun v =>
                      if v / 2 ≤ d then
                        let anc := (parentInStruct A)^[d - v / 2] u
                        if v % 2 = 0 then anc else U.getD (yIdxOf anc) 0
                      else 0
                    evalStepGuided A k φ.matrix (k - (d + 1)) (some u) valOf by
              obtain ⟨yIdxOf, hy, hev⟩ := this k le_rfl
              exact ⟨yIdxOf, fun u hu => hy u hu ((huniqV_iff u).1 hu).2,
                fun u hu => hev u hu ((huniqV_iff u).1 hu).2⟩
            intro dmax
            induction dmax with
            | zero =>
              intro _; exact ⟨fun _ => 0, fun _ _ h => absurd h (Nat.not_lt_zero _),
                fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
            | succ dmax ih =>
              intro hdle
              obtain ⟨yPrev, hyPrev, hevPrev⟩ := ih (by omega)
              -- For each `u ∈ uniqueV` with `depthInStruct A u = dmax`, pick `y_u ∈ U` from
              -- `hholds` (if `dmax = 0`) or `hevPrev (parentInStruct A u)` (if `dmax > 0`)!
              have hex_step : ∀ u, u ∈ uniqueV → depthInStruct A u = dmax →
                  ∃ j < n, let valOf : ℕ → ℕ := fun v =>
                      if v / 2 ≤ dmax then
                        let anc := (parentInStruct A)^[dmax - v / 2] u
                        if v % 2 = 0 then anc
                        else if v / 2 = dmax then U.getD j 0
                        else U.getD (yPrev anc) 0
                      else 0
                    evalStepGuided A k φ.matrix (k - (dmax + 1)) (some u) valOf := by
                intro u hu hdu
                have huU := ((huniqV_iff u).1 hu).1
                cases dmax with
                | zero =>
                  have hrt : A.holds 1 [u] := by simpa [hdu] using (hdep_spec u huU).2.1
                  have hk_eq : k = (k - 1) + 1 := by omega
                  have h1 : evalStepGuided A k φ.matrix ((k - 1) + 1) none (fun _ => 0) :=
                    hk_eq ▸ hholds
                  obtain ⟨y, hyU, hrest⟩ := h1 u huU hrt
                  obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hyU
                  refine ⟨j, hj, ?_⟩
                  have hval_eq : ∀ (rem : ℕ) (v₁ v₂ : ℕ → ℕ) (p : Option ℕ),
                      (∀ x, x < 2 * (k - rem) → v₁ x = v₂ x) →
                      evalStepGuided A k φ.matrix rem p v₁ →
                      evalStepGuided A k φ.matrix rem p v₂ := by
                    intro rem; induction rem with
                    | zero =>
                      intro v₁ v₂ _ hag hev
                      have hfree : ∀ x ∈ φ.matrix.freeVars, v₁ x = v₂ x := fun x hx =>
                        hag x (by simpa using hV.2 x hx)
                      have hcongr : ∀ (ψ : QFFormula), (∀ x ∈ ψ.freeVars, v₁ x = v₂ x) →
                          (ψ.eval A v₁ ↔ ψ.eval A v₂) := by
                        intro ψ; induction ψ with
                        | top | bot => intro _; exact Iff.rfl
                        | eq a b =>
                          intro h; simp only [QFFormula.eval_eq]
                          rw [h a (by simp [QFFormula.freeVars_eq
                            ]), h b (by simp [QFFormula.freeVars_eq])]
                        | rel r xs =>
                          intro h; simp only [QFFormula.eval_rel]
                          have : xs.map v₁ = xs.map v₂ := List.map_congr_left fun z hz => h z hz
                          rw [this]
                        | neg ψ ihψ => intro h; simp only [QFFormula.eval_neg, ihψ h]
                        | and ψ₁ ψ₂ ih₁ ih₂ =>
                          intro h; simp only [QFFormula.eval_and]
                          rw [ih₁ fun z hz => h z (List.mem_append_left _ hz),
                            ih₂ fun z hz => h z (List.mem_append_right _ hz)]
                        | or ψ₁ ψ₂ ih₁ ih₂ =>
                          intro h; simp only [QFFormula.eval_or]
                          rw [ih₁ fun z hz => h z (List.mem_append_left _ hz),
                            ih₂ fun z hz => h z (List.mem_append_right _ hz)]
                      exact (hcongr φ.matrix hfree).1 hev
                    | succ rem ihr =>
                      intro v₁ v₂ p hag hev x hx hgd
                      obtain ⟨y', hy', hrest'⟩ := hev x hx hgd
                      refine ⟨y', hy', ihr _ _ (some x) (fun z hz => ?_) hrest'⟩
                      by_cases hz1 : z = 2 * (k - (rem + 1)) + 1
                      · subst hz1; simp
                      · by_cases hz0 : z = 2 * (k - (rem + 1))
                        · subst hz0; simp
                        · rw [Function.update_of_ne hz1, Function.update_of_ne hz0,
                            Function.update_of_ne hz1, Function.update_of_ne hz0]
                          exact hag z (by omega)
                  refine hval_eq (k - 1) _ _ (some u) (fun x hx => ?_) hrest
                  have hx2 : x < 2 := by omega
                  have hx_sub : k - (k - 1 + 1) = 0 := by omega
                  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
                  · simp [hx_sub]
                  · simp only [hx_sub, Nat.mul_zero, Nat.zero_add, Function.update_self,
                      Nat.zero_le, ↓reduceIte, show 1 / 2 = 0 by omega,
                      show (1 : ℕ) % 2 ≠ 0 by omega]
                    rw [List.getD_eq_getElem U 0 hj, hjEq]
                | succ d' =>
                  have hnrt : ¬ A.holds 1 [u] := (hdep_spec u huU).2.2 0 (by omega)
                  obtain ⟨hpU, hpr⟩ := (parentInStruct_spec hF huU).2 hnrt
                  have hdp : depthInStruct A (parentInStruct A u) = d' := by
                    have := hdep_parent huU hnrt; omega
                  have hpV : parentInStruct A u ∈ uniqueV := (huniqV_iff _).2 ⟨hpU, by omega⟩
                  have hprev := hevPrev _ hpV (by omega)
                  have hrem_eq : k - (d' + 1) = (k - (d' + 1 + 1)) + 1 := by omega
                  dsimp only at hprev
                  rw [hdp, hrem_eq] at hprev
                  obtain ⟨y, hyU, hrest⟩ := hprev u huU hpr
                  obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hyU
                  refine ⟨j, hj, ?_⟩
                  have hval_eq : ∀ (rem : ℕ) (v₁ v₂ : ℕ → ℕ) (p : Option ℕ),
                      (∀ x, x < 2 * (k - rem) → v₁ x = v₂ x) →
                      evalStepGuided A k φ.matrix rem p v₁ →
                      evalStepGuided A k φ.matrix rem p v₂ := by
                    intro rem; induction rem with
                    | zero =>
                      intro v₁ v₂ _ hag hev
                      have hfree : ∀ x ∈ φ.matrix.freeVars, v₁ x = v₂ x := fun x hx =>
                        hag x (by simpa using hV.2 x hx)
                      have hcongr : ∀ (ψ : QFFormula), (∀ x ∈ ψ.freeVars, v₁ x = v₂ x) →
                          (ψ.eval A v₁ ↔ ψ.eval A v₂) := by
                        intro ψ; induction ψ with
                        | top | bot => intro _; exact Iff.rfl
                        | eq a b =>
                          intro h; simp only [QFFormula.eval_eq]
                          rw [h a (by simp [QFFormula.freeVars_eq
                            ]), h b (by simp [QFFormula.freeVars_eq])]
                        | rel r xs =>
                          intro h; simp only [QFFormula.eval_rel]
                          have : xs.map v₁ = xs.map v₂ := List.map_congr_left fun z hz => h z hz
                          rw [this]
                        | neg ψ ihψ => intro h; simp only [QFFormula.eval_neg, ihψ h]
                        | and ψ₁ ψ₂ ih₁ ih₂ =>
                          intro h; simp only [QFFormula.eval_and]
                          rw [ih₁ fun z hz => h z (List.mem_append_left _ hz),
                            ih₂ fun z hz => h z (List.mem_append_right _ hz)]
                        | or ψ₁ ψ₂ ih₁ ih₂ =>
                          intro h; simp only [QFFormula.eval_or]
                          rw [ih₁ fun z hz => h z (List.mem_append_left _ hz),
                            ih₂ fun z hz => h z (List.mem_append_right _ hz)]
                      exact (hcongr φ.matrix hfree).1 hev
                    | succ rem ihr =>
                      intro v₁ v₂ p hag hev x hx hgd
                      obtain ⟨y', hy', hrest'⟩ := hev x hx hgd
                      refine ⟨y', hy', ihr _ _ (some x) (fun z hz => ?_) hrest'⟩
                      by_cases hz1 : z = 2 * (k - (rem + 1)) + 1
                      · subst hz1; simp
                      · by_cases hz0 : z = 2 * (k - (rem + 1))
                        · subst hz0; simp
                        · rw [Function.update_of_ne hz1, Function.update_of_ne hz0,
                            Function.update_of_ne hz1, Function.update_of_ne hz0]
                          exact hag z (by omega)
                  refine hval_eq (k - (d' + 1 + 1)) _ _ (some u) (fun x hx => ?_) hrest
                  have hsub1 : k - (k - (d' + 1 + 1) + 1) = d' + 1 := by omega
                  have hx_le : x / 2 ≤ d' + 1 := by omega
                  by_cases hxeq : x / 2 = d' + 1
                  · by_cases hmod : x % 2 = 0
                    · have hx0 : x = 2 * (d' + 1) := by omega
                      rw [hx0, hsub1, Function.update_of_ne (by omega), Function.update_self]
                      simp
                    · have hx1 : x = 2 * (d' + 1) + 1 := by omega
                      rw [hx1, hsub1, Function.update_self]
                      have h1 : (2 * (d' + 1) + 1) / 2 = d' + 1 := by omega
                      have h2 : (2 * (d' + 1) + 1) % 2 = 1 := by omega
                      simp only [h1, h2, le_rfl, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
                      rw [List.getD_eq_getElem U 0 hj, hjEq]
                  · have hxlt : x / 2 ≤ d' := by omega
                    rw [hsub1, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                    simp only [hxlt, hx_le, hxeq, ↓reduceIte]
                    have hiter_p : (parentInStruct A)^[d' - x / 2] (parentInStruct A u) =
                        (parentInStruct A)^[d' + 1 - x / 2] u := by
                      rw [← Function.iterate_succ_apply,
                        show (d' - x / 2).succ = d' + 1 - x / 2 by omega]
                    rw [hiter_p]
              let yNext : ℕ → ℕ := fun u =>
                if hu : u ∈ uniqueV then
                  if hdu : depthInStruct A u = dmax then (hex_step u hu hdu).choose
                  else yPrev u
                else 0
              refine ⟨yNext, fun u hu hd => ?_, fun u hu hd => ?_⟩
              · dsimp only [yNext]
                simp only [hu, ↓reduceDIte]
                split_ifs with hdu
                · exact (hex_step u hu hdu).choose_spec.1
                · exact hyPrev u hu (by omega)
              · by_cases hdu : depthInStruct A u = dmax
                · have hev := (hex_step u hu hdu).choose_spec.2
                  dsimp only at hev ⊢
                  rw [hdu]
                  have hfun : (fun v =>
                      if v / 2 ≤ dmax then
                        let anc := (parentInStruct A)^[dmax - v / 2] u
                        if v % 2 = 0 then anc else U.getD (yNext anc) 0
                      else 0) =
                    (fun v =>
                      if v / 2 ≤ dmax then
                        let anc := (parentInStruct A)^[dmax - v / 2] u
                        if v % 2 = 0 then anc
                        else if v / 2 = dmax then U.getD (hex_step u hu hdu).choose 0
                        else U.getD (yPrev anc) 0
                      else 0) := by
                    funext v
                    by_cases hvle : v / 2 ≤ dmax
                    · simp only [hvle, ↓reduceIte]
                      by_cases hmod : v % 2 = 0
                      · simp only [hmod, ↓reduceIte]
                      · simp only [hmod, ↓reduceIte]
                        by_cases hveq : v / 2 = dmax
                        · simp only [hveq, Nat.sub_self, Function.iterate_zero_apply, ↓reduceIte,
                            yNext, hu, hdu, ↓reduceDIte]
                        · simp only [hveq, ↓reduceIte]
                          set anc := (parentInStruct A)^[dmax - v / 2] u
                          have huU := ((huniqV_iff u).1 hu).1
                          obtain ⟨hancU, hancd⟩ := hdep_iter huU (dmax - v / 2) (by omega)
                          change anc ∈ U at hancU
                          change depthInStruct A anc = depthInStruct A u - (dmax - v / 2) at hancd
                          have hancV : anc ∈ uniqueV := (huniqV_iff anc).2 ⟨hancU, by omega⟩
                          have hancne : depthInStruct A anc ≠ dmax := by omega
                          simp [yNext, hancV, hancne]
                    · simp only [hvle, ↓reduceIte]
                  rw [hfun]; exact hev
                · have hev := hevPrev u hu (by omega)
                  dsimp only at hev ⊢
                  have hfun : (fun v =>
                      if v / 2 ≤ depthInStruct A u then
                        let anc := (parentInStruct A)^[depthInStruct A u - v / 2] u
                        if v % 2 = 0 then anc else U.getD (yNext anc) 0
                      else 0) =
                    (fun v =>
                      if v / 2 ≤ depthInStruct A u then
                        let anc := (parentInStruct A)^[depthInStruct A u - v / 2] u
                        if v % 2 = 0 then anc else U.getD (yPrev anc) 0
                      else 0) := by
                    funext v
                    by_cases hvle : v / 2 ≤ depthInStruct A u
                    · simp only [hvle, ↓reduceIte]
                      by_cases hmod : v % 2 = 0
                      · simp only [hmod, ↓reduceIte]
                      · simp only [hmod, ↓reduceIte]
                        set anc := (parentInStruct A)^[depthInStruct A u - v / 2] u
                        have huU := ((huniqV_iff u).1 hu).1
                        obtain ⟨hancU, hancd⟩ :=
                          hdep_iter huU (depthInStruct A u - v / 2) (by omega)
                        change anc ∈ U at hancU
                        change depthInStruct A anc =
                          depthInStruct A u - (depthInStruct A u - v / 2) at hancd
                        have hancV : anc ∈ uniqueV := (huniqV_iff anc).2 ⟨hancU, by omega⟩
                        have hancne : depthInStruct A anc ≠ dmax := by omega
                        simp [yNext, hancV, hancne]
                    · simp only [hvle, ↓reduceIte]
                  rw [hfun]; exact hev
          obtain ⟨yIdxOf, hyIdx, hsk_ev⟩ := hskolem_u
          -- Define the canonical `valOf u` and `trueMask u` for every `u ∈ uniqueV`!
          let valOf : ℕ → ℕ → ℕ := fun u v =>
            if v / 2 ≤ depthInStruct A u then
              let anc := (parentInStruct A)^[depthInStruct A u - v / 2] u
              if v % 2 = 0 then anc else U.getD (yIdxOf anc) 0
            else 0
          let atomBit : ℕ → ℕ → Bool := fun u t =>
            let tok := toks.getD t (Sum.inl 0)
            if tokMaxLevel tok > depthInStruct A u then false
            else match tok with
              | Sum.inl _ => false
              | Sum.inr (Sum.inl (a, b)) => decide (valOf u a = valOf u b)
              | Sum.inr (Sum.inr (r, xs)) => decide (A.holds r (xs.map (valOf u)))
          let maskOf : ℕ → ℕ := fun u =>
            ((List.range m).map fun t => if atomBit u t then 2 ^ t else 0).sum
          let η : ℕ → ℕ := fun u => yIdxOf u * pow2m + maskOf u
          have hmask_lt : ∀ u, maskOf u < pow2m := fun u => sum_pow2_lt (atomBit u) m
          have hmask_bit : ∀ u t, (maskOf u).testBit t = (decide (t < m) && atomBit u t) :=
            fun u t => testBit_sum_pow2 (atomBit u) m t
          -- Helper: `valOf w` at its own depth `depthInStruct A w`!
          have hval_self : ∀ w, valOf w (2 * depthInStruct A w) = w ∧
              valOf w (2 * depthInStruct A w + 1) = U.getD (yIdxOf w) 0 := fun w => by
            dsimp only [valOf]
            have h1 : (2 * depthInStruct A w) / 2 = depthInStruct A w := by omega
            have h2 : (2 * depthInStruct A w + 1) / 2 = depthInStruct A w := by omega
            have h3 : (2 * depthInStruct A w) % 2 = 0 := by omega
            have h4 : (2 * depthInStruct A w + 1) % 2 = 1 := by omega
            simp only [h1, h2, h3, h4, le_rfl, Nat.sub_self, Function.iterate_zero_apply,
              ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, and_self]
          -- Helper: `domMaskOk` holds at every `u ∈ uniqueV`!
          have hdom_ok : ∀ u ∈ uniqueV,
              domMaskOk A toks k (depthInStruct A u) u (U.getD (yIdxOf u) 0) (maskOf u) = true := by
            intro u hu
            set d := depthInStruct A u
            have hdk : d < k := ((huniqV_iff u).1 hu).2
            simp only [domMaskOk_eq]
            rw [Bool.and_eq_true]
            constructor
            · rw [List.all_eq_true]
              intro t ht
              rw [List.mem_range] at ht
              have htb := hmask_bit u t
              change t < m at ht
              simp only [ht, decide_true, Bool.true_and] at htb
              set tok := toks.getD t (Sum.inl 0)
              have hlen2 := tokVars_length_le_two hsig.1 hV ht
              cases htok : tok with
              | inl _ =>
                have htok' : toks.getD t (Sum.inl 0) = .inl _ := htok
                rw [htb]; dsimp only [atomBit]; rw [htok']
                split_ifs <;> rfl
              | inr s =>
                have htok' : toks.getD t (Sum.inl 0) = .inr s := htok
                dsimp only
                by_cases hgt : tokMaxLevel (.inr s) > d
                · simp only [hgt, ↓reduceIte]
                  rw [htb]; dsimp only [atomBit]; rw [htok']
                  have hgt' : tokMaxLevel (.inr s) > depthInStruct A u := hgt
                  simp only [hgt', ↓reduceIte]; rfl
                · simp only [hgt, ↓reduceIte]
                  by_cases hemp : (tokVars (.inr s)).isEmpty && (d == 0)
                  · simp only [hemp, ↓reduceIte, beq_iff_eq]
                    have hvars_nil : tokVars (.inr s) = [] :=
                      List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 hemp).1
                    have hd0 : d = 0 := beq_iff_eq.1 (Bool.and_eq_true_iff.1 hemp).2
                    rw [htb]; dsimp only [atomBit]; rw [htok']
                    change (if tokMaxLevel (.inr s) > d then false else _) = _
                    simp only [hgt, ↓reduceIte]
                    have hvs : valOf u 0 = u ∧ valOf u 1 = U.getD (yIdxOf u) 0 := by
                      have h := hval_self u
                      change valOf u (2 * d) = u ∧ valOf u (2 * d + 1) = U.getD (yIdxOf u) 0 at h
                      rw [hd0] at h; exact h
                    have hev := evalAtom2_eq_of_levels (A := A) (val := valOf u)
                      (i := 0) (j := 0)
                      (fun v hv => by rw [hvars_nil] at hv; exact False.elim (List.not_mem_nil hv))
                      hvs hvs
                    cases s with
                    | inl q => exact (hev.1 q.1 q.2 rfl).symm
                    | inr q => exact (hev.2 q.1 q.2 rfl).symm
                  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
                    by_cases hsame : !(tokVars (.inr s)).isEmpty &&
                        (tokMaxLevel (.inr s) == d) && (tokMinLevel (.inr s) == d)
                    · simp only [hsame, ↓reduceIte, beq_iff_eq]
                      have hml : tokMaxLevel (.inr s) = d :=
                        beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hsame).1).2
                      have hmn : tokMinLevel (.inr s) = d :=
                        beq_iff_eq.1 (Bool.and_eq_true_iff.1 hsame).2
                      rw [htb]; dsimp only [atomBit]; rw [htok']
                      change (if tokMaxLevel (.inr s) > d then false else _) = _
                      simp only [hgt, ↓reduceIte]
                      have hev := evalAtom2_eq_of_levels (A := A) (val := valOf u)
                        (i := d) (j := d)
                        (fun v hv => by
                          rcases tokLevels_two (tok := .inr s) (by rw [← htok']; exact hlen2) v hv
                            with h1 | h2
                          · left; rw [h1, hmn]
                          · right; rw [h2, hml])
                        (hval_self u) (hval_self u)
                      cases s with
                      | inl q => exact (hev.1 q.1 q.2 rfl).symm
                      | inr q => exact (hev.2 q.1 q.2 rfl).symm
                    · simp [hsame]
            · split_ifs with hdk1
              · have hd_eq : d + 1 = k := beq_iff_eq.1 hdk1
                have hsk := hsk_ev u hu
                have hsub0 : k - (d + 1) = 0 := by omega
                dsimp only at hsk; rw [show depthInStruct A u = d from rfl, hsub0] at hsk
                have hspec := evalToksRevRange_spec A (valOf u) (maskOf u) φ.matrix 0 toks []
                  (fun i _ => by simp [toks]) (fun i hi => by
                    have hi' : i < m := hi
                    rw [Nat.zero_add, hmask_bit u i]
                    simp only [hi', decide_true, Bool.true_and]
                    dsimp only [atomBit]
                    have hml : tokMaxLevel (toks.getD i (Sum.inl 0)) ≤ d := by
                      have hvars : ∀ v ∈ tokVars (toks.getD i (Sum.inl 0)), v < 2 * k := by
                        have hall := List.all_eq_true.1 hgvB
                        have hti := hall (toks.getD i (Sum.inl 0))
                          (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
                        cases h : toks.getD i (Sum.inl 0) with
                        | inl _ => simp [tokVars_inl]
                        | inr s =>
                          cases s with
                          | inl q =>
                            rcases q with ⟨a, b⟩
                            rw [h] at hti; simp only [Bool.and_eq_true, decide_eq_true_eq] at hti
                            intro v hv; simp only [tokVars_eq, List.mem_cons, List.not_mem_nil,
                              or_false] at hv
                            rcases hv with rfl | rfl <;> [exact hti.1; exact hti.2]
                          | inr q =>
                            rw [h] at hti
                            simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hti
                            intro v hv; exact hti.2 v hv
                      simp only [tokMaxLevel_eq]
                      suffices ∀ (l : List ℕ) (acc : ℕ), acc ≤ d → (∀ v ∈ l, v < 2 * k) →
                          l.foldl (fun a v => max a (v / 2)) acc ≤ d from
                        this _ 0 (Nat.zero_le _) hvars
                      intro l; induction l with
                      | nil => intro acc hacc _; exact hacc
                      | cons v vs ihv =>
                        intro acc hacc hvs; simp only [List.foldl_cons]
                        exact ihv _ (Nat.max_le.2 ⟨hacc, by
                          have := hvs v List.mem_cons_self; omega⟩)
                          fun w hw => hvs w (List.mem_cons_of_mem _ hw)
                    have hngt : ¬ tokMaxLevel (toks.getD i (Sum.inl 0)) > depthInStruct A u := by
                      change ¬ tokMaxLevel (toks.getD i (Sum.inl 0)) > d; omega
                    simp only [hngt, ↓reduceIte]
                    exact ⟨fun a b heq => by rw [heq], fun r xs heq => by rw [heq]⟩)
                simp only [evalToksRev_eq]
                rw [hspec]; exact decide_eq_true hsk
              · rfl
          -- Prove `η` satisfies all domain and edge constraints of `J`!
          refine ⟨η, fun u hu => (hdom_iff u (η u)).2
              ⟨hu, yIdxOf u, hyIdx u hu, maskOf u, hmask_lt u, rfl, hdom_ok u hu⟩,
            fun u hu v hv hadj => ?_⟩
          -- For any edge `uv` in `J`, one is an ancestor of the other!
          have hpm_aux : ∀ u2 ∈ uniqueV, ∀ step < depthInStruct A u2,
              let u1 := (parentInStruct A)^[step + 1] u2
              pairMaskOk A toks (depthInStruct A u2 - (step + 1)) u1
                (U.getD (yIdxOf u1) 0) (maskOf u1)
                (depthInStruct A u2) u2 (U.getD (yIdxOf u2) 0) (maskOf u2) = true := by
            intro u2 hu2 step hst
            set u1 := (parentInStruct A)^[step + 1] u2
            set d2 := depthInStruct A u2
            set d1 := d2 - (step + 1)
            have hu2U := ((huniqV_iff u2).1 hu2).1
            have hd1_eq : depthInStruct A u1 = d1 := (hdep_iter hu2U (step + 1) (by omega)).2
            have hval_agree : ∀ v, v / 2 ≤ d1 → valOf u2 v = valOf u1 v := fun v hv => by
              dsimp only [valOf]
              rw [hd1_eq]
              have hv2 : v / 2 ≤ depthInStruct A u2 := by change v / 2 ≤ d2; omega
              simp only [hv, hv2, ↓reduceIte]
              have hiter : (parentInStruct A)^[d1 - v / 2] u1 =
                  (parentInStruct A)^[d2 - v / 2] u2 := by
                dsimp only [u1]
                rw [← Function.iterate_add_apply,
                  show (d1 - v / 2) + (step + 1) = d2 - v / 2 by omega]
              rw [hiter]
            simp only [pairMaskOk_eq]
            rw [List.all_eq_true]
            intro t ht
            rw [List.mem_range] at ht
            change t < m at ht
            have htb1 := hmask_bit u1 t
            have htb2 := hmask_bit u2 t
            simp only [ht, decide_true, Bool.true_and] at htb1 htb2
            set tok := toks.getD t (Sum.inl 0)
            have hlen2 := tokVars_length_le_two hsig.1 hV ht
            cases htok : tok with
            | inl _ => rfl
            | inr s =>
              have htok' : toks.getD t (Sum.inl 0) = .inr s := htok
              dsimp only
              by_cases hle1 : tokMaxLevel (.inr s) ≤ d1
              · simp only [hle1, ↓reduceIte, beq_iff_eq]
                rw [htb1, htb2]; dsimp only [atomBit]; rw [htok', hd1_eq]
                change (if tokMaxLevel (.inr s) > d2 then false else _) =
                  (if tokMaxLevel (.inr s) > d1 then false else _)
                have hngt1 : ¬ tokMaxLevel (.inr s) > d1 := by omega
                have hngt2 : ¬ tokMaxLevel (.inr s) > d2 := by omega
                simp only [hngt1, hngt2, ↓reduceIte]
                have hvars_le : ∀ v ∈ tokVars (.inr s), v / 2 ≤ d1 := by
                  intro v hv
                  have hvm : v / 2 ≤ tokMaxLevel (.inr s) := by
                    simp only [tokMaxLevel_eq]
                    suffices ∀ (l : List ℕ) (acc : ℕ),
                        v ∈ l → v / 2 ≤ l.foldl (fun a w => max a (w / 2)) acc from
                      this _ 0 hv
                    intro l; induction l with
                    | nil => intro _ h; exact False.elim (List.not_mem_nil h)
                    | cons w ws ihw =>
                      intro acc hmem
                      rcases List.mem_cons.1 hmem with rfl | hmem'
                      · have hmono : ∀ (l' : List ℕ) (a : ℕ),
                            a ≤ l'.foldl (fun b z => max b (z / 2)) a := by
                          intro l'; induction l' with
                          | nil => intro _; exact le_rfl
                          | cons z zs ihz =>
                            intro a; simp only [List.foldl_cons]
                            exact le_trans (Nat.le_max_left _ _) (ihz _)
                        simp only [List.foldl_cons]
                        exact le_trans (Nat.le_max_right _ _) (hmono ws _)
                      · simp only [List.foldl_cons]; exact ihw _ hmem'
                  omega
                cases s with
                | inl q =>
                  rcases q with ⟨a, b⟩
                  dsimp only
                  rw [hval_agree a (hvars_le a (by simp [tokVars_eq])),
                    hval_agree b (hvars_le b (by simp [tokVars_eq]))]
                | inr q =>
                  dsimp only
                  have hmap : q.2.map (valOf u2) = q.2.map (valOf u1) :=
                    List.map_congr_left fun v hv => hval_agree v (hvars_le v hv)
                  rw [hmap]
              · simp only [hle1, ↓reduceIte]
                by_cases hcross : !(tokVars (.inr s)).isEmpty &&
                    (tokMinLevel (.inr s) == d1) && (tokMaxLevel (.inr s) == d2)
                · simp only [hcross, ↓reduceIte, beq_iff_eq]
                  have hmn : tokMinLevel (.inr s) = d1 :=
                    beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hcross).1).2
                  have hml : tokMaxLevel (.inr s) = d2 :=
                    beq_iff_eq.1 (Bool.and_eq_true_iff.1 hcross).2
                  rw [htb2]; dsimp only [atomBit]; rw [htok']
                  change (if tokMaxLevel (.inr s) > d2 then false else _) = _
                  have hngt2 : ¬ tokMaxLevel (.inr s) > d2 := by omega
                  simp only [hngt2, ↓reduceIte]
                  have hv1_0 : valOf u2 (2 * d1) = u1 := by
                    dsimp only [valOf]
                    have h1 : (2 * d1) / 2 = d1 := by omega
                    have h2 : (2 * d1) % 2 = 0 := by omega
                    have hle : d1 ≤ depthInStruct A u2 := by change d1 ≤ d2; omega
                    simp only [h1, h2, hle, ↓reduceIte]
                    change (parentInStruct A)^[d2 - d1] u2 = u1
                    rw [show d2 - d1 = step + 1 by omega]
                  have hv1_1 : valOf u2 (2 * d1 + 1) = U.getD (yIdxOf u1) 0 := by
                    dsimp only [valOf]
                    have h1 : (2 * d1 + 1) / 2 = d1 := by omega
                    have h2 : (2 * d1 + 1) % 2 = 1 := by omega
                    have hle : d1 ≤ depthInStruct A u2 := by change d1 ≤ d2; omega
                    simp only [h1, h2, hle, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
                    change U.getD (yIdxOf ((parentInStruct A)^[d2 - d1] u2)) 0 =
                      U.getD (yIdxOf u1) 0
                    rw [show d2 - d1 = step + 1 by omega]
                  have hev := evalAtom2_eq_of_levels (A := A) (val := valOf u2)
                    (i := d1) (j := d2)
                    (fun v hv => by
                      rcases tokLevels_two (tok := .inr s) (by rw [← htok']; exact hlen2) v hv
                        with h1 | h2
                      · left; rw [h1, hmn]
                      · right; rw [h2, hml])
                    ⟨hv1_0, hv1_1⟩ (hval_self u2)
                  cases s with
                  | inl q => exact (hev.1 q.1 q.2 rfl).symm
                  | inr q => exact (hev.2 q.1 q.2 rfl).symm
                · simp [hcross]
          rw [Graph.toSimpleGraph_adj] at hadj
          rcases hadj.2 with h1 | h2
          · left
            simp only [J, edges, List.mem_flatMap, List.mem_map, List.mem_range,
              Prod.mk.injEq] at h1
            obtain ⟨w, hw, step, hst, rfl, rfl⟩ := h1
            have hu1U := (hdep_iter ((huniqV_iff w).1 hw).1 (step + 1) (by omega)).1
            have hu1d := (hdep_iter ((huniqV_iff w).1 hw).1 (step + 1) (by omega)).2
            have hu1V : (parentInStruct A)^[step + 1] w ∈ uniqueV :=
              (huniqV_iff _).2 ⟨hu1U, by have := ((huniqV_iff w).1 hw).2; omega⟩
            refine (hcon_iff _ _ _ _).2 ⟨hw, step, hst, rfl,
              yIdxOf _, hyIdx _ hu1V, maskOf _, hmask_lt _,
              yIdxOf w, hyIdx w hw, maskOf w, hmask_lt w,
              rfl, rfl, ?_, hdom_ok w hw, hpm_aux w hw step hst⟩
            rw [← hu1d]; exact hdom_ok _ hu1V
          · right
            simp only [J, edges, List.mem_flatMap, List.mem_map, List.mem_range,
              Prod.mk.injEq] at h2
            obtain ⟨w, hw, step, hst, rfl, rfl⟩ := h2
            have hu1U := (hdep_iter ((huniqV_iff w).1 hw).1 (step + 1) (by omega)).1
            have hu1d := (hdep_iter ((huniqV_iff w).1 hw).1 (step + 1) (by omega)).2
            have hu1V : (parentInStruct A)^[step + 1] w ∈ uniqueV :=
              (huniqV_iff _).2 ⟨hu1U, by have := ((huniqV_iff w).1 hw).2; omega⟩
            refine (hcon_iff _ _ _ _).2 ⟨hw, step, hst, rfl,
              yIdxOf _, hyIdx _ hu1V, maskOf _, hmask_lt _,
              yIdxOf w, hyIdx w hw, maskOf w, hmask_lt w,
              rfl, rfl, ?_, hdom_ok w hw, hpm_aux w hw step hst⟩
            rw [← hu1d]; exact hdom_ok _ hu1V
  · have hcond : (!checkForestShaped sig A || !checkGuidedValid sig φ) = true := by
      cases h1 : checkForestShaped sig A <;> cases h2 : checkGuidedValid sig φ <;> simp_all
    simp only [hcond, ↓reduceIte]
    exact ⟨fun h => False.elim (noBinCSPTD_not_mem h), fun ⟨hF, hV, _⟩ =>
      False.elim (hvalid ⟨(checkForestShaped_eq_true_iff sig A).2 hF,
        (checkGuidedValid_eq_true_iff sig φ).2 hV⟩)⟩

theorem forestFOMCToBinCSPTD_param_le (sig : RelSig) (I : ForestFOMCInstance) :
    (forestFOMCToBinCSPTD sig I).param ≤ I.param := by
  have hblocks_le : I.sentence.blocks ≤ I.param := by
    change I.sentence.blocks ≤
      (encPair encUnary encQFFormula (I.sentence.blocks, I.sentence.matrix)).length
    rw [length_encPair, encUnary_apply, List.length_replicate]
    omega
  simp only [forestFOMCToBinCSPTD_eq, BinCSPTDInstance.param_eq]
  split_ifs <;> simp [yesBinCSPTD_eq, noBinCSPTD_eq, hblocks_le]

end

end Papers.arxiv_2208_12543
