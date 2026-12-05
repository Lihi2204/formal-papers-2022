module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Young, "Modeling Asymptotic
   Complexity Using ACL2", arXiv:2205.11700, https://arxiv.org/abs/2205.11700, DOI:
   https://doi.org/10.4204/EPTCS.359.9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11700.BinarySearchSpec

/-!
# Binary Search Functional Correctness and Logarithmic Complexity

This module proves iterative-to-recursive bridge theorems, concrete execution traces, functional
correctness (`binarysearch_correct`), unconditional worst-case step bounds, the logarithmic
time-complexity theorem (`binarysearch_logarithmic_lemma`, `worstCaseBinarySearchSteps_isBigO`),
and the `Cslib.CostIsBigO` bound (`binarysearch_costIsBigO`) for the primary imperative binary
search program `binarysearch` in William D. Young, *Modeling Asymptotic Complexity Using ACL2*
(`arXiv:2205.11700`), Sections 3.3, 4.1, and 4.2.

## Main definitions

- `Papers.arxiv_2205_11700.worstCaseBinarySearchSteps`: closed-form worst-case step bound
  `13 + 26 * acl2Log2 n`.

## Main results

- **Iterative-to-recursive bridges**:
  `Papers.arxiv_2205_11700.binarysearch_bridge`,
  `Papers.arxiv_2205_11700.binarysearch_returning_bridge`,
  `Papers.arxiv_2205_11700.binarysearch_returning_bridge_of_mem`,
  `Papers.arxiv_2205_11700.binarysearch_nonreturning_bridge`,
  `Papers.arxiv_2205_11700.binarysearch_correct`.
- **Concrete execution traces (Section 3.3)**:
  `Papers.arxiv_2205_11700.binarysearch_trace_found`,
  `Papers.arxiv_2205_11700.binarysearch_trace_notFound`,
  `Papers.arxiv_2205_11700.binarysearch_trace_timeout`.
- **Unconditional and logarithmic complexity**:
  `Papers.arxiv_2205_11700.binarysearch_steps_le_unconditional`,
  `Papers.arxiv_2205_11700.binarysearch_steps_le_all`,
  `Papers.arxiv_2205_11700.binarysearch_logarithmic_lemma`,
  `Papers.arxiv_2205_11700.binarysearch_logarithmic_nonvacuity`,
  `Papers.arxiv_2205_11700.binarysearch_logarithmic_uniform`,
  `Papers.arxiv_2205_11700.binarysearch_steps_le_worstCase`,
  `Papers.arxiv_2205_11700.worstCaseBinarySearchSteps_isBigO`,
  `Papers.arxiv_2205_11700.binarysearch_costIsBigO`.

## Source correspondence

- `modeling-asymptotic-complexity-in-acl2.tex`,
  Section 3.3 (lines 587–630): `binarysearch_trace_found`, `binarysearch_trace_notFound`, and
  `binarysearch_trace_timeout`.
- Section 4.1 (lines 708–776): `binarysearch_bridge`, `binarysearch_returning_bridge`,
  `binarysearch_returning_bridge_of_mem`, and `binarysearch_correct`.
- Section 4.2 (, lines 901–913): `binarysearch_logarithmic_lemma` (`c = 51`,
  `n₀ = 26`), `binarysearch_logarithmic_uniform`, `binarysearch_steps_le_unconditional`,
  `worstCaseBinarySearchSteps_isBigO`, and `binarysearch_costIsBigO`.
-/

public section

open Filter

namespace Papers.arxiv_2205_11700

private theorem binarysearchLoopBody_step_eq (keyExpr lstExpr : Expr)
    (hkf : IsFreshSearchExpr keyExpr) (hlf : IsFreshSearchExpr lstExpr)
    {vars : Env} {q : ℚ} {qs : List ℚ} {low high : ℤ}
    (hkey : exeval keyExpr true vars = { ok := true, val := .num q, steps := 1 })
    (hlst : exeval lstExpr true vars = { ok := true, val := .list (qs.map .num), steps := 1 })
    (hlow : lookupEnv "low" vars = some (.num low))
    (hhigh : lookupEnv "high" vars = some (.num high))
    (hlo : 0 ≤ low) (hle : low ≤ high) (hhi : high < qs.length)
    (steps count : ℕ) :
    let newmid := (low + high) / 2
    let vars₁ := storeEnv "mid" (.num newmid) vars
    let idx := newmid.toNat
    have hidx : idx < qs.length := by omega
    let v := qs[idx]'hidx
    run (binarysearchLoopBody keyExpr lstExpr) .ok vars steps (count + 1) =
      if q = v then
        { status := .returned, vars := storeEnv "result" (.num newmid) vars₁,
          steps := steps + 14 }
      else if q < v then
        { status := .ok, vars := storeEnv "high" (.num ((newmid - 1 : ℤ) : ℚ)) vars₁,
          steps := steps + 22 }
      else
        { status := .ok, vars := storeEnv "low" (.num ((newmid + 1 : ℤ) : ℚ)) vars₁,
          steps := steps + 22 } := by
  intro newmid vars₁ idx hidx v
  have hmidStep := binarysearch_mid_assign_and_ind lstExpr hlf hlst hlow hhigh
    hlo hle (by simpa using hhi) steps count
  rcases hmidStep with ⟨hassignMid, hind₁, hmid₁, -, -⟩
  have hind₁' : exeval (.ind (.var "mid") lstExpr) true vars₁ =
      { ok := true, val := .num v, steps := 3 } := by
    simpa [v] using hind₁
  have hkey₁ : exeval keyExpr true vars₁ = { ok := true, val := .num q, steps := 1 } := by
    rw [exeval_storeEnv_of_fresh hkf (Or.inr (Or.inr (Or.inl rfl))) _ vars, hkey]
  have heq_test := exeval_eq_of_num hkey₁ hind₁'
  have hlt_test := exeval_lt_of_num hkey₁ hind₁'
  rw [run_binarysearchLoopBody_eq keyExpr lstExpr hassignMid]
  by_cases hqv : q = v
  · rw [run_ifElse_of_true heq_test (by simp [hqv]), run_ret_of_ok (exeval_var_of_some hmid₁)]
    simp only [hqv, ↓reduceIte]
    congr 1; omega
  · rw [run_ifElse_of_false heq_test (by simp [hqv])]
    by_cases hqlt : q < v
    · have hhigh_sub : exeval (.sub (.var "mid") (.lit (.num 1))) true vars₁ =
          { ok := true, val := .num ((newmid - 1 : ℤ) : ℚ), steps := 3 } := by
        rw [exeval_sub_of_num (exeval_var_of_some hmid₁) (exeval_lit (.num 1) vars₁)]
        push_cast; rfl
      rw [run_ifElse_of_true hlt_test (by simp [hqlt]), run_assignVar_of_ok hhigh_sub]
      simp only [hqv, hqlt, ↓reduceIte]
      push_cast; congr 1; omega
    · have hlow_add : exeval (.add (.var "mid") (.lit (.num 1))) true vars₁ =
          { ok := true, val := .num ((newmid + 1 : ℤ) : ℚ), steps := 3 } := by
        rw [exeval_add_of_num (exeval_var_of_some hmid₁) (exeval_lit (.num 1) vars₁)]
        push_cast; rfl
      rw [run_ifElse_of_false hlt_test (by simp [hqlt]), run_assignVar_of_ok hlow_add]
      simp only [hqv, hqlt, ↓reduceIte]
      push_cast; congr 1; omega

private theorem binarysearchLoop_bridge_aux (keyExpr lstExpr : Expr)
    (hkf : IsFreshSearchExpr keyExpr) (hlf : IsFreshSearchExpr lstExpr)
    (q : ℚ) (qs : List ℚ) :
    ∀ (w : ℕ) (low : ℤ) (mid : Option ℤ) (high : ℤ) (calls : ℕ)
      (vars : Env) (steps count : ℕ),
      w = (high - low + 1).toNat →
      0 ≤ low →
      high < qs.length →
      exeval keyExpr true vars = { ok := true, val := .num q, steps := 1 } →
      exeval lstExpr true vars = { ok := true, val := .list (qs.map .num), steps := 1 } →
      lookupEnv "low" vars = some (.num low) →
      lookupEnv "high" vars = some (.num high) →
      (∀ m, mid = some m → lookupEnv "mid" vars = some (.num m)) →
      let res := recursiveBSHelper q qs low mid high calls
      (count ≤ res.calls - calls →
        (run (binarysearchLoop keyExpr lstExpr) .ok vars steps count).status = .timedOut) ∧
      (res.calls - calls < count →
        run (binarysearchLoop keyExpr lstExpr) .ok vars steps count =
          if res.success then
            { status := .returned,
              vars := match res.mid with
                | some m => storeEnv "result" (.num m)
                    (storeEnv "mid" (.num m) (storeEnv "high" (.num res.high)
                      (storeEnv "low" (.num res.low) vars)))
                | none => vars,
              steps := steps + 18 + 26 * (res.calls - calls) }
          else
            { status := .ok,
              vars := match res.mid with
                | some m => storeEnv "mid" (.num m)
                    (storeEnv "high" (.num res.high) (storeEnv "low" (.num res.low) vars))
                | none => vars,
              steps := steps + 4 + 26 * (res.calls - calls) })
  | w, low, mid, high, calls, vars, steps, count, hw, hlo, hhi, hkey, hlst, hlow, hhigh, hmid => by
    subst hw
    dsimp only
    by_cases hlt_hl : high < low
    · have hres : recursiveBSHelper q qs low mid high calls =
          { success := false, low := low, mid := mid, high := high, calls := calls } := by
        rw [recursiveBSHelper_unfold]; simp [hlt_hl]
      rw [hres]
      simp only [Nat.sub_self, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
      refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
      · obtain rfl : count = 0 := by omega
        simp
      · cases count with
        | zero => omega
        | succ c' =>
          have hcond : exeval (.le (.var "low") (.var "high")) true vars =
              { ok := true, val := .bool false, steps := 3 } := by
            rw [exeval_le_of_num (exeval_var_of_some hlow) (exeval_var_of_some hhigh)]
            simp [show ¬(low ≤ high) by omega]
          rw [run_binarysearchLoop_of_false keyExpr lstExpr hcond (Value.isTruthy_bool false)]
          cases mid with
          | none => congr 1; omega
          | some m =>
            have hm := hmid m rfl
            dsimp only
            rw [storeEnv_id_of_lookup hlow, storeEnv_id_of_lookup hhigh,
              storeEnv_id_of_lookup hm]
            congr 1; omega
    · have hle : low ≤ high := by omega
      have hcond : exeval (.le (.var "low") (.var "high")) true vars =
          { ok := true, val := .bool true, steps := 3 } := by
        rw [exeval_le_of_num (exeval_var_of_some hlow) (exeval_var_of_some hhigh)]
        simp [hle]
      set newmid := (low + high) / 2
      have hidx : newmid.toNat < qs.length := by omega
      have hget : qs[newmid.toNat]? = some (qs[newmid.toNat]'hidx) :=
        List.getElem?_eq_getElem hidx
      have hnot : ¬(high < low ∨ low < 0) := by omega
      have hlo_some : (lookupEnv "low" vars).isSome := by simp [hlow]
      have hhi_some : (lookupEnv "high" vars).isSome := by simp [hhigh]
      by_cases hqv : q = qs[newmid.toNat]'hidx
      · have hres : recursiveBSHelper q qs low mid high calls =
            { success := true, low := low, mid := some newmid, high := high, calls := calls } := by
          rw [recursiveBSHelper_unfold]
          simp only [hnot, newmid, hget, hqv, ↓reduceIte]
        rw [hres]
        simp only [Nat.sub_self, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
        refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
        · obtain rfl : count = 0 := by omega
          simp
        · cases count with
          | zero => omega
          | succ c' =>
            rw [run_binarysearchLoop_of_true keyExpr lstExpr hcond (Value.isTruthy_bool true)]
            have hbody := binarysearchLoopBody_step_eq keyExpr lstExpr hkf hlf hkey hlst hlow
              hhigh hlo hle hhi (1 + steps + 3) c'
            simp only [newmid, hqv, ↓reduceIte] at hbody
            rw [hbody, run_of_ne_ok _ (show Status.returned ≠ .ok by decide)]
            dsimp only
            rw [storeEnv_id_of_lookup hlow, storeEnv_id_of_lookup hhigh]
            congr 1; omega
      · by_cases hqlt : q < qs[newmid.toNat]'hidx
        · have hres : recursiveBSHelper q qs low mid high calls =
              recursiveBSHelper q qs low (some newmid) (newmid - 1) (calls + 1) := by
            rw [recursiveBSHelper_unfold]
            simp only [hnot, newmid, hget, hqv, hqlt, ↓reduceIte]
          let vars' := storeEnv "high" (.num ((newmid - 1 : ℤ) : ℚ))
            (storeEnv "mid" (.num newmid) vars)
          have hkey' : exeval keyExpr true vars' = { ok := true, val := .num q, steps := 1 } := by
            dsimp [vars']
            rw [exeval_storeEnv_of_fresh hkf (Or.inr (Or.inl rfl)),
              exeval_storeEnv_of_fresh hkf (Or.inr (Or.inr (Or.inl rfl))), hkey]
          have hlst' : exeval lstExpr true vars' =
              { ok := true, val := .list (qs.map .num), steps := 1 } := by
            dsimp [vars']
            rw [exeval_storeEnv_of_fresh hlf (Or.inr (Or.inl rfl)),
              exeval_storeEnv_of_fresh hlf (Or.inr (Or.inr (Or.inl rfl))), hlst]
          have hlow' : lookupEnv "low" vars' = some (.num low) := by simp [vars', hlow]
          have hhigh' : lookupEnv "high" vars' = some (.num ((newmid - 1 : ℤ) : ℚ)) := by
            simp [vars']
          have hmid' : ∀ m, some newmid = some m → lookupEnv "mid" vars' = some (.num m) := by
            intro m hm; cases hm; simp [vars']
          have hcalls_ge : calls + 1 ≤
              (recursiveBSHelper q qs low (some newmid) (newmid - 1) (calls + 1)).calls := by
            rw [recursiveBSHelper_calls_shift]; dsimp; omega
          refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
          · cases count with
            | zero => simp
            | succ c' =>
              have ih' := binarysearchLoop_bridge_aux keyExpr lstExpr hkf hlf q qs
                ((newmid - 1) - low + 1).toNat low (some newmid) (newmid - 1) (calls + 1)
                vars' (steps + 26) c' rfl hlo (by omega) hkey' hlst' hlow' hhigh' hmid'
              rw [run_binarysearchLoop_of_true keyExpr lstExpr hcond (Value.isTruthy_bool true)]
              have hbody := binarysearchLoopBody_step_eq keyExpr lstExpr hkf hlf hkey hlst hlow
                hhigh hlo hle hhi (1 + steps + 3) c'
              simp only [newmid, hqv, hqlt, ↓reduceIte] at hbody
              rw [hbody, show 1 + steps + 3 + 22 = steps + 26 by omega]
              dsimp only
              rw [hres] at hc
              exact ih'.1 (by omega)
          · cases count with
            | zero => omega
            | succ c' =>
              have ih' := binarysearchLoop_bridge_aux keyExpr lstExpr hkf hlf q qs
                ((newmid - 1) - low + 1).toNat low (some newmid) (newmid - 1) (calls + 1)
                vars' (steps + 26) c' rfl hlo (by omega) hkey' hlst' hlow' hhigh' hmid'
              rw [run_binarysearchLoop_of_true keyExpr lstExpr hcond (Value.isTruthy_bool true)]
              have hbody := binarysearchLoopBody_step_eq keyExpr lstExpr hkf hlf hkey hlst hlow
                hhigh hlo hle hhi (1 + steps + 3) c'
              simp only [newmid, hqv, hqlt, ↓reduceIte] at hbody
              rw [hbody, show 1 + steps + 3 + 22 = steps + 26 by omega]
              dsimp only
              rw [hres] at hc
              have ih_res := ih'.2 (by omega)
              rw [ih_res, hres]
              by_cases hnew : low ≤ newmid - 1
              · obtain ⟨m', hm'⟩ := recursiveBSHelper_mid_isSome_of_le q qs low (some newmid)
                  (newmid - 1) (calls + 1) hlo hnew (by omega)
                split_ifs with hs
                · rw [hm']
                  dsimp only [vars']
                  rw [normalizeSearchVars_of_high hlo_some hhi_some]
                  congr 1; omega
                · rw [hm']
                  dsimp only [vars']
                  rw [normalizeSearchVars_of_high hlo_some hhi_some]
                  congr 1; omega
              · have hres_base : recursiveBSHelper q qs low (some newmid) (newmid - 1) (calls + 1) =
                    { success := false, low := low, mid := some newmid,
                      high := newmid - 1, calls := calls + 1 } := by
                  rw [recursiveBSHelper_unfold]
                  simp only [show newmid - 1 < low ∨ low < 0 by omega, ↓reduceIte]
                rw [hres_base]
                simp only [Bool.false_eq_true, ↓reduceIte]
                dsimp only [vars']
                rw [normalizeSearchVars_of_high hlo_some hhi_some]
                congr 1; omega
        · have hres : recursiveBSHelper q qs low mid high calls =
              recursiveBSHelper q qs (newmid + 1) (some newmid) high (calls + 1) := by
            rw [recursiveBSHelper_unfold]
            simp only [hnot, newmid, hget, hqv, hqlt, ↓reduceIte]
          let vars' := storeEnv "low" (.num ((newmid + 1 : ℤ) : ℚ))
            (storeEnv "mid" (.num newmid) vars)
          have hkey' : exeval keyExpr true vars' = { ok := true, val := .num q, steps := 1 } := by
            dsimp [vars']
            rw [exeval_storeEnv_of_fresh hkf (Or.inl rfl),
              exeval_storeEnv_of_fresh hkf (Or.inr (Or.inr (Or.inl rfl))), hkey]
          have hlst' : exeval lstExpr true vars' =
              { ok := true, val := .list (qs.map .num), steps := 1 } := by
            dsimp [vars']
            rw [exeval_storeEnv_of_fresh hlf (Or.inl rfl),
              exeval_storeEnv_of_fresh hlf (Or.inr (Or.inr (Or.inl rfl))), hlst]
          have hlow' : lookupEnv "low" vars' = some (.num ((newmid + 1 : ℤ) : ℚ)) := by
            simp [vars']
          have hhigh' : lookupEnv "high" vars' = some (.num high) := by simp [vars', hhigh]
          have hmid' : ∀ m, some newmid = some m → lookupEnv "mid" vars' = some (.num m) := by
            intro m hm; cases hm; simp [vars']
          have hcalls_ge : calls + 1 ≤
              (recursiveBSHelper q qs (newmid + 1) (some newmid) high (calls + 1)).calls := by
            rw [recursiveBSHelper_calls_shift]; dsimp; omega
          refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
          · cases count with
            | zero => simp
            | succ c' =>
              have ih' := binarysearchLoop_bridge_aux keyExpr lstExpr hkf hlf q qs
                (high - (newmid + 1) + 1).toNat (newmid + 1) (some newmid) high (calls + 1)
                vars' (steps + 26) c' rfl (by omega) hhi hkey' hlst' hlow' hhigh' hmid'
              rw [run_binarysearchLoop_of_true keyExpr lstExpr hcond (Value.isTruthy_bool true)]
              have hbody := binarysearchLoopBody_step_eq keyExpr lstExpr hkf hlf hkey hlst hlow
                hhigh hlo hle hhi (1 + steps + 3) c'
              simp only [newmid, hqv, hqlt, ↓reduceIte] at hbody
              rw [hbody, show 1 + steps + 3 + 22 = steps + 26 by omega]
              dsimp only
              rw [hres] at hc
              exact ih'.1 (by omega)
          · cases count with
            | zero => omega
            | succ c' =>
              have ih' := binarysearchLoop_bridge_aux keyExpr lstExpr hkf hlf q qs
                (high - (newmid + 1) + 1).toNat (newmid + 1) (some newmid) high (calls + 1)
                vars' (steps + 26) c' rfl (by omega) hhi hkey' hlst' hlow' hhigh' hmid'
              rw [run_binarysearchLoop_of_true keyExpr lstExpr hcond (Value.isTruthy_bool true)]
              have hbody := binarysearchLoopBody_step_eq keyExpr lstExpr hkf hlf hkey hlst hlow
                hhigh hlo hle hhi (1 + steps + 3) c'
              simp only [newmid, hqv, hqlt, ↓reduceIte] at hbody
              rw [hbody, show 1 + steps + 3 + 22 = steps + 26 by omega]
              dsimp only
              rw [hres] at hc
              have ih_res := ih'.2 (by omega)
              rw [ih_res, hres]
              by_cases hnew : newmid + 1 ≤ high
              · obtain ⟨m', hm'⟩ := recursiveBSHelper_mid_isSome_of_le q qs (newmid + 1)
                  (some newmid) high (calls + 1) (by omega) hnew hhi
                split_ifs with hs
                · rw [hm']
                  dsimp only [vars']
                  rw [normalizeSearchVars_of_low hlo_some hhi_some]
                  congr 1; omega
                · rw [hm']
                  dsimp only [vars']
                  rw [normalizeSearchVars_of_low hlo_some hhi_some]
                  congr 1; omega
              · have hres_base :
                    recursiveBSHelper q qs (newmid + 1) (some newmid) high (calls + 1) =
                    { success := false, low := newmid + 1, mid := some newmid,
                      high := high, calls := calls + 1 } := by
                  rw [recursiveBSHelper_unfold]
                  simp only [show high < newmid + 1 ∨ newmid + 1 < 0 by omega, ↓reduceIte]
                rw [hres_base]
                simp only [Bool.false_eq_true, ↓reduceIte]
                dsimp only [vars']
                rw [normalizeSearchVars_of_low hlo_some hhi_some]
                congr 1; omega

/-- Unified iterative-to-recursive bridge theorem for `binarysearch`:
given fresh `keyExpr` and `lstExpr` evaluating in 1 step to `q` and `qs`,
`(run (binarysearch keyExpr lstExpr) .ok vars 0 count).status ≠ .timedOut` holds iff
`res.calls < count`, and in that case the full final state (`status`, `vars`, and `steps`) matches
`recursiveBSHelper q qs 0 none (qs.length - 1) 0` identically. -/
theorem binarysearch_bridge (keyExpr lstExpr : Expr)
    (hkf : IsFreshSearchExpr keyExpr) (hlf : IsFreshSearchExpr lstExpr)
    {vars : Env} {q : ℚ} {qs : List ℚ}
    (hkey : exeval keyExpr true vars = { ok := true, val := .num q, steps := 1 })
    (hlst : exeval lstExpr true vars = { ok := true, val := .list (qs.map .num), steps := 1 })
    (count : ℕ) :
    let res := recursiveBSHelper q qs 0 none ((qs.length : ℤ) - 1) 0
    ((run (binarysearch keyExpr lstExpr) .ok vars 0 count).status ≠ .timedOut ↔
        res.calls < count) ∧
      (res.calls < count →
        run (binarysearch keyExpr lstExpr) .ok vars 0 count =
          { status := .returned,
            vars := match res.mid with
              | some m => storeEnv "result" (.num (if res.success then m else -1))
                  (storeEnv "mid" (.num m) (storeEnv "high" (.num res.high)
                    (storeEnv "low" (.num res.low) vars)))
              | none => storeEnv "result" (.num (-1))
                  (storeEnv "high" (.num res.high) (storeEnv "low" (.num res.low) vars)),
            steps := (if res.success then 25 else 13) + 26 * res.calls }) := by
  intro res
  let vars₀ := storeEnv "high" (.num (((qs.length : ℤ) - 1 : ℤ) : ℚ))
    (storeEnv "low" (.num 0) vars)
  have hkey₀ : exeval keyExpr true vars₀ = { ok := true, val := .num q, steps := 1 } := by
    dsimp [vars₀]
    rw [exeval_storeEnv_of_fresh hkf (Or.inr (Or.inl rfl)),
      exeval_storeEnv_of_fresh hkf (Or.inl rfl), hkey]
  have hlst₀ : exeval lstExpr true vars₀ =
      { ok := true, val := .list (qs.map .num), steps := 1 } := by
    dsimp [vars₀]
    rw [exeval_storeEnv_of_fresh hlf (Or.inr (Or.inl rfl)),
      exeval_storeEnv_of_fresh hlf (Or.inl rfl), hlst]
  have hlow₀ : lookupEnv "low" vars₀ = some (.num 0) := by
    simp [vars₀, lookupEnv_storeEnv_of_ne (show "low" ≠ "high" by decide)]
  have hhigh₀ : lookupEnv "high" vars₀ = some (.num (((qs.length : ℤ) - 1 : ℤ) : ℚ)) := by
    simp [vars₀]
  have hmid₀ : ∀ m, (none : Option ℤ) = some m → lookupEnv "mid" vars₀ = some (.num m) := by
    intro m hm; cases hm
  have hloop := binarysearchLoop_bridge_aux keyExpr lstExpr hkf hlf q qs
    ((qs.length : ℤ) - 1 - 0 + 1).toNat 0 none ((qs.length : ℤ) - 1) 0 vars₀ 7 count rfl
    le_rfl (by omega) hkey₀ hlst₀ hlow₀ hhigh₀ hmid₀
  dsimp only [Nat.sub_zero] at hloop
  have hvars₀_norm : ∀ (l h : Value),
      storeEnv "high" h (storeEnv "low" l vars₀) = storeEnv "high" h (storeEnv "low" l vars) := by
    intro l h
    dsimp [vars₀]
    rw [storeEnv_comm_of_isSome_right (show "high" ≠ "low" by decide) (by simp),
      storeEnv_storeEnv_self, storeEnv_storeEnv_self]
  refine ⟨?_, ?_⟩
  · constructor
    · intro hnt
      by_contra hle
      have hc : count ≤ res.calls := Nat.le_of_not_lt hle
      rcases eq_or_lt_of_le (Nat.zero_le count) with rfl | hpos
      · simp at hnt
      · rw [run_binarysearch_eq keyExpr lstExpr hlf hlst hpos] at hnt
        rw [List.length_map] at hnt
        have hto : (run (binarysearchLoop keyExpr lstExpr) .ok vars₀ 7 count).status =
            .timedOut := hloop.1 hc
        dsimp only [vars₀] at hto
        dsimp only at hnt
        rw [hto] at hnt
        simp only [reduceCtorEq, ↓reduceIte] at hnt
        exact hnt hto
    · intro hc
      have hpos : 0 < count := lt_of_le_of_lt (Nat.zero_le _) hc
      rw [run_binarysearch_eq keyExpr lstExpr hlf hlst hpos]
      rw [List.length_map]
      rw [hloop.2 hc]
      split_ifs <;> simp
  · intro hc
    have hpos : 0 < count := lt_of_le_of_lt (Nat.zero_le _) hc
    rw [run_binarysearch_eq keyExpr lstExpr hlf hlst hpos]
    rw [List.length_map]
    rw [hloop.2 hc]
    dsimp only [res] at *
    by_cases hs : (recursiveBSHelper q qs 0 none ((qs.length : ℤ) - 1) 0).success = true
    · simp only [hs, ↓reduceIte]
      obtain ⟨m, hm⟩ := recursiveBSHelper_mid_isSome_of_success hs
      simp [hm, hvars₀_norm]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases hm : (recursiveBSHelper q qs 0 none ((qs.length : ℤ) - 1) 0).mid with
      | none =>
        have hlen0 : qs.length = 0 := by
          by_contra hne
          have hpos : 0 ≤ (qs.length : ℤ) - 1 := by omega
          obtain ⟨m, hm'⟩ := recursiveBSHelper_mid_isSome_of_le q qs 0 none ((qs.length : ℤ) - 1) 0
            le_rfl hpos (by omega)
          rw [hm] at hm'; cases hm'
        have hbase : recursiveBSHelper q qs 0 none ((qs.length : ℤ) - 1) 0 =
            { success := false, low := 0, mid := none,
              high := (qs.length : ℤ) - 1, calls := 0 } := by
          rw [recursiveBSHelper_unfold]
          simp [hlen0]
        simp [hbase, vars₀]
      | some m =>
        simp [hvars₀_norm]; omega

/-- Returning bridge theorem from Section 4.1 (lines 716–725):
whenever `recursiveBSHelper` succeeds (`success = true`) and `binarysearch` does not time out,
the output state equals `(returned, (store 'result endmid (store 'mid endmid (store 'high endhigh
(store 'low endlow vars)))), 25 + 26 * endcalls)`. -/
theorem binarysearch_returning_bridge (keyExpr lstExpr : Expr)
    (hkf : IsFreshSearchExpr keyExpr) (hlf : IsFreshSearchExpr lstExpr)
    {vars : Env} {q : ℚ} {qs : List ℚ} {count : ℕ}
    (hkey : exeval keyExpr true vars = { ok := true, val := .num q, steps := 1 })
    (hlst : exeval lstExpr true vars = { ok := true, val := .list (qs.map .num), steps := 1 })
    (hnotTimedOut : (run (binarysearch keyExpr lstExpr) .ok vars 0 count).status ≠ .timedOut)
    (hs : (recursiveBSHelper q qs 0 none ((qs.length : ℤ) - 1) 0).success = true) :
    let res := recursiveBSHelper q qs 0 none ((qs.length : ℤ) - 1) 0
    ∃ endmid : ℤ, res.mid = some endmid ∧
      run (binarysearch keyExpr lstExpr) .ok vars 0 count =
        { status := .returned,
          vars := storeEnv "result" (.num endmid)
            (storeEnv "mid" (.num endmid) (storeEnv "high" (.num res.high)
              (storeEnv "low" (.num res.low) vars))),
          steps := 25 + 26 * res.calls } := by
  have hbr := binarysearch_bridge keyExpr lstExpr hkf hlf hkey hlst count
  have hlt := hbr.1.mp hnotTimedOut
  obtain ⟨m, hm⟩ := recursiveBSHelper_mid_isSome_of_success hs
  refine ⟨m, hm, ?_⟩
  rw [hbr.2 hlt, hm, hs]
  simp

/-- Returning bridge theorem for a sorted list containing `q` (Section 4.1, lines 708–726):
whenever `q ∈ qs` for sorted `qs`, `binarysearch` returns the exact final state and step count
`25 + 26 * endcalls` computed by `recursiveBSHelper`. -/
theorem binarysearch_returning_bridge_of_mem (keyExpr lstExpr : Expr)
    (hkf : IsFreshSearchExpr keyExpr) (hlf : IsFreshSearchExpr lstExpr)
    {vars : Env} {q : ℚ} {qs : List ℚ} {count : ℕ}
    (hkey : exeval keyExpr true vars = { ok := true, val := .num q, steps := 1 })
    (hlst : exeval lstExpr true vars = { ok := true, val := .list (qs.map .num), steps := 1 })
    (hsorted : qs.SortedLE) (hmem : q ∈ qs)
    (hnotTimedOut : (run (binarysearch keyExpr lstExpr) .ok vars 0 count).status ≠ .timedOut) :
    let res := recursiveBSHelper q qs 0 none ((qs.length : ℤ) - 1) 0
    ∃ endmid : ℤ, res.mid = some endmid ∧
      run (binarysearch keyExpr lstExpr) .ok vars 0 count =
        { status := .returned,
          vars := storeEnv "result" (.num endmid)
            (storeEnv "mid" (.num endmid) (storeEnv "high" (.num res.high)
              (storeEnv "low" (.num res.low) vars))),
          steps := 25 + 26 * res.calls } :=
  binarysearch_returning_bridge keyExpr lstExpr hkf hlf hkey hlst hnotTimedOut
    (recursiveBSHelper_success_of_mem hsorted hmem)

/-- Non-returning bridge theorem for non-empty lists (`qs ≠ []`). -/
theorem binarysearch_nonreturning_bridge (keyExpr lstExpr : Expr)
    (hkf : IsFreshSearchExpr keyExpr) (hlf : IsFreshSearchExpr lstExpr)
    {vars : Env} {q : ℚ} {qs : List ℚ} {count : ℕ}
    (hkey : exeval keyExpr true vars = { ok := true, val := .num q, steps := 1 })
    (hlst : exeval lstExpr true vars = { ok := true, val := .list (qs.map .num), steps := 1 })
    (hnotTimedOut : (run (binarysearch keyExpr lstExpr) .ok vars 0 count).status ≠ .timedOut)
    (hns : (recursiveBSHelper q qs 0 none ((qs.length : ℤ) - 1) 0).success = false)
    (hne : qs ≠ []) :
    let res := recursiveBSHelper q qs 0 none ((qs.length : ℤ) - 1) 0
    ∃ endmid : ℤ, res.mid = some endmid ∧
      run (binarysearch keyExpr lstExpr) .ok vars 0 count =
        { status := .returned,
          vars := storeEnv "result" (.num (-1))
            (storeEnv "mid" (.num endmid) (storeEnv "high" (.num res.high)
              (storeEnv "low" (.num res.low) vars))),
          steps := 13 + 26 * res.calls } := by
  have hbr := binarysearch_bridge keyExpr lstExpr hkf hlf hkey hlst count
  have hlt := hbr.1.mp hnotTimedOut
  have hlen : 0 < qs.length := List.length_pos_of_ne_nil hne
  obtain ⟨m, hm⟩ := recursiveBSHelper_mid_isSome_of_le q qs 0 none ((qs.length : ℤ) - 1) 0
    le_rfl (by omega) (by omega)
  refine ⟨m, hm, ?_⟩
  rw [hbr.2 hlt, hm, hns]
  simp

/-- Combined functional correctness of imperative `binarysearch`:
on a sorted list `qs`, the value stored in `"result"` equals `recursiveBS2 q qs`, which yields an
index holding `q` when `q ∈ qs` and `-1` when `q ∉ qs`. -/
theorem binarysearch_correct (vars : Env) (count : ℕ) (q : ℚ) (qs : List ℚ)
    (hkey : lookupEnv "key" vars = some (.num q))
    (hlst : lookupEnv "lst" vars = some (.list (qs.map .num)))
    (hsorted : qs.SortedLE)
    (hnotTimedOut : (run (binarysearch (.var "key") (.var "lst")) .ok vars 0 count).status ≠
      .timedOut) :
    let r := run (binarysearch (.var "key") (.var "lst")) .ok vars 0 count
    r.status = .returned ∧
      lookupEnv "result" r.vars = some (.num (recursiveBS2 q qs)) ∧
      (q ∈ qs → 0 ≤ recursiveBS2 q qs ∧ (recursiveBS2 q qs).toNat < qs.length ∧
        qs[(recursiveBS2 q qs).toNat]? = some q) ∧
      (q ∉ qs → recursiveBS2 q qs = -1) := by
  have hkf : IsFreshSearchExpr (.var "key") := isFreshSearchExpr_var (by decide) (by decide)
    (by decide) (by decide)
  have hlf : IsFreshSearchExpr (.var "lst") := isFreshSearchExpr_var (by decide) (by decide)
    (by decide) (by decide)
  have hbr := binarysearch_bridge (.var "key") (.var "lst") hkf hlf
    (exeval_var_of_some hkey) (exeval_var_of_some hlst) count
  have hlt := hbr.1.mp hnotTimedOut
  have hrun := hbr.2 hlt
  have hrec := recursiveBS_eq_recursiveBS2 q qs
  have hsearches := recursiveBS2_searches q qs hsorted
  refine ⟨?_, ?_, hsearches.1, hsearches.2⟩
  · rw [hrun]
  · rw [hrun]
    dsimp only
    cases hm : (recursiveBSHelper q qs 0 none ((qs.length : ℤ) - 1) 0).mid with
    | none =>
      have hs_false : (recursiveBSHelper q qs 0 none ((qs.length : ℤ) - 1) 0).success =
          false := by
        by_contra hs
        have hs' : (recursiveBSHelper q qs 0 none ((qs.length : ℤ) - 1) 0).success = true := by
          cases h : (recursiveBSHelper q qs 0 none ((qs.length : ℤ) - 1) 0).success <;> simp_all
        obtain ⟨m, hm'⟩ := recursiveBSHelper_mid_isSome_of_success hs'
        rw [hm] at hm'; cases hm'
      have hval : recursiveBS2 q qs = -1 := by
        rw [← hrec, recursiveBS_eq_of_not_success hs_false]
      simp [hval]
    | some m =>
      by_cases hs : (recursiveBSHelper q qs 0 none ((qs.length : ℤ) - 1) 0).success = true
      · have hval : recursiveBS2 q qs = m := by
          rw [← hrec, recursiveBS_eq_of_success hs hm]
        simp [hs, hval]
      · have hs_false : (recursiveBSHelper q qs 0 none ((qs.length : ℤ) - 1) 0).success =
            false := by
          cases h : (recursiveBSHelper q qs 0 none ((qs.length : ℤ) - 1) 0).success <;> simp_all
        have hval : recursiveBS2 q qs = -1 := by
          rw [← hrec, recursiveBS_eq_of_not_success hs_false]
        simp [hs_false, hval]

/-- Concrete Trace 1 from Section 3.3 (lines 587–594):
searching for `4` in `[0, 1, 2, 3, 4, 5, 6, 7]` returns `4` in `77` steps. -/
theorem binarysearch_trace_found :
    let xs : List ℚ := [0, 1, 2, 3, 4, 5, 6, 7]
    run (binarysearch (.lit (.num 4)) (.lit (.list (xs.map .num)))) .ok [] 0 10 =
      { status := .returned,
        vars := [("low", .num 4), ("high", .num 4), ("mid", .num 4), ("result", .num 4)],
        steps := 77 } := by
  intro xs
  have hrec : recursiveBSHelper (4 : ℚ) xs 0 none ((xs.length : ℤ) - 1) 0 =
      { success := true, low := 4, mid := some 4, high := 4, calls := 2 } := by
    iterate 2
      rw [recursiveBSHelper_unfold]
      norm_num [xs, List.length_cons, List.length_nil,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [recursiveBSHelper_unfold]
    norm_num [xs, List.getElem?_cons_zero, List.getElem?_cons_succ]
  have hbr := binarysearch_bridge (.lit (.num 4)) (.lit (.list (xs.map .num)))
    (isFreshSearchExpr_lit _) (isFreshSearchExpr_lit _)
    (exeval_lit (.num 4) []) (exeval_lit (.list (xs.map .num)) []) 10
  have hlt : (recursiveBSHelper (4 : ℚ) xs 0 none ((xs.length : ℤ) - 1) 0).calls < 10 := by
    rw [hrec]; decide
  rw [hbr.2 hlt, hrec]
  simp

/-- Concrete Trace 2 from Section 3.3 (lines 607–615):
searching for `4` in `[0, 1, 3, 5, 7, 9, 10]` returns `-1` in `91` steps. -/
theorem binarysearch_trace_notFound :
    let xs : List ℚ := [0, 1, 3, 5, 7, 9, 10]
    let vars₀ : Env := [("key", .num 4), ("lst", .list (xs.map .num))]
    run (binarysearch (.var "key") (.var "lst")) .ok vars₀ 0 10 =
      { status := .returned,
        vars := [("key", .num 4), ("lst", .list (xs.map .num)),
          ("low", .num 3), ("high", .num 2), ("mid", .num 2), ("result", .num (-1))],
        steps := 91 } := by
  intro xs vars₀
  have hrec : recursiveBSHelper (4 : ℚ) xs 0 none ((xs.length : ℤ) - 1) 0 =
      { success := false, low := 3, mid := some 2, high := 2, calls := 3 } := by
    iterate 3
      rw [recursiveBSHelper_unfold]
      norm_num [xs, List.length_cons, List.length_nil,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [recursiveBSHelper_unfold]
    norm_num
  have hkf : IsFreshSearchExpr (.var "key") := isFreshSearchExpr_var (by decide) (by decide)
    (by decide) (by decide)
  have hlf : IsFreshSearchExpr (.var "lst") := isFreshSearchExpr_var (by decide) (by decide)
    (by decide) (by decide)
  have hbr := binarysearch_bridge (.var "key") (.var "lst") hkf hlf
    (exeval_var_of_some (s := "key") (vars := vars₀) (v := .num 4) (by simp [vars₀]))
    (exeval_var_of_some (s := "lst") (vars := vars₀) (v := .list (xs.map .num)) (by simp [vars₀]))
    10
  have hlt : (recursiveBSHelper (4 : ℚ) xs 0 none ((xs.length : ℤ) - 1) 0).calls < 10 := by
    rw [hrec]; decide
  rw [hbr.2 hlt, hrec]
  simp [vars₀]

/-- Concrete Trace 3 from Section 3.3 (lines 623–630):
running the same search with insufficient clock `count = 1` times out after `33` steps with
`low = 0`, `high = 2`, and `mid = 3`. -/
theorem binarysearch_trace_timeout :
    let xs : List ℚ := [0, 1, 3, 5, 7, 9, 10]
    let vars₀ : Env := [("key", .num 4), ("lst", .list (xs.map .num))]
    run (binarysearch (.var "key") (.var "lst")) .ok vars₀ 0 1 =
      { status := .timedOut,
        vars := [("key", .num 4), ("lst", .list (xs.map .num)),
          ("low", .num 0), ("high", .num 2), ("mid", .num 3)],
        steps := 33 } := by
  intro xs vars₀
  have hkf : IsFreshSearchExpr (.var "key") := isFreshSearchExpr_var (by decide) (by decide)
    (by decide) (by decide)
  have hlf : IsFreshSearchExpr (.var "lst") := isFreshSearchExpr_var (by decide) (by decide)
    (by decide) (by decide)
  rw [run_binarysearch_eq (.var "key") (.var "lst") hlf
    (exeval_var_of_some (v := .list (xs.map .num)) (by simp [vars₀])) (count := 1) (by decide)]
  dsimp only
  let vars₁ := storeEnv "high" (.num 6) (storeEnv "low" (.num 0) vars₀)
  have hcond : exeval (.le (.var "low") (.var "high")) true vars₁ =
      { ok := true, val := .bool true, steps := 3 } := by
    rw [exeval_le_of_num (exeval_var_of_some (v := .num 0) (by simp [vars₁, vars₀]))
      (exeval_var_of_some (v := .num 6) (by simp [vars₁, vars₀]))]
    simp
  have hkey₁ : exeval (.var "key") true vars₁ = { ok := true, val := .num 4, steps := 1 } :=
    exeval_var_of_some (by simp [vars₁, vars₀])
  have hlst₁ : exeval (.var "lst") true vars₁ =
      { ok := true, val := .list (xs.map .num), steps := 1 } :=
    exeval_var_of_some (by simp [vars₁, vars₀])
  have hbody := binarysearchLoopBody_step_eq (.var "key") (.var "lst") hkf hlf hkey₁ hlst₁
    (low := 0) (high := 6) (by simp [vars₁, vars₀]) (by simp [vars₁, vars₀])
    (by omega) (by omega) (by simp [xs]) 11 0
  simp only [show (0 + 6 : ℤ) / 2 = 3 by decide, xs] at hbody
  have hbody' : run (binarysearchLoopBody (.var "key") (.var "lst")) .ok vars₁ 11 1 =
      { status := .ok,
        vars := storeEnv "high" (.num 2) (storeEnv "mid" (.num 3) vars₁),
        steps := 33 } := by
    rw [hbody]; norm_num
  have hloop : run (binarysearchLoop (.var "key") (.var "lst")) .ok vars₁ 7 1 =
      { status := .timedOut,
        vars := storeEnv "high" (.num 2) (storeEnv "mid" (.num 3) vars₁),
        steps := 33 } := by
    rw [run_binarysearchLoop_of_true (.var "key") (.var "lst") hcond (Value.isTruthy_bool true)]
    dsimp only
    rw [hbody', run_zero]
  have hloop' : run (binarysearchLoop (.var "key") (.var "lst")) .ok
      (storeEnv "high" (.num (((xs.map Value.num).length : ℤ) - 1 : ℤ))
        (storeEnv "low" (.num 0) vars₀)) 7 1 =
      { status := .timedOut,
        vars := storeEnv "high" (.num 2) (storeEnv "mid" (.num 3) vars₁),
        steps := 33 } := by
    simpa [vars₁, xs] using hloop
  rw [hloop']
  simp [vars₁, vars₀]

private theorem binarysearchLoop_steps_le_unconditional_aux :
    ∀ (w : ℕ) (low high : ℤ) (xs : List Value) (vars : Env) (steps count : ℕ),
      w = (high - low + 1).toNat →
      0 ≤ low →
      high < xs.length →
      lookupEnv "lst" vars = some (.list xs) →
      lookupEnv "low" vars = some (.num low) →
      lookupEnv "high" vars = some (.num high) →
      (run (binarysearchLoop (.var "key") (.var "lst")) .ok vars steps count).steps ≤
        steps + 4 + 26 * acl2Log2 w
  | w, low, high, xs, vars, steps, count, hw, hlo, hhi, hlst, hlow, hhigh => by
    subst hw
    cases count with
    | zero => rw [run_zero]; simp; omega
    | succ c' =>
      by_cases hlt_hl : high < low
      · have hcond : exeval (.le (.var "low") (.var "high")) true vars =
            { ok := true, val := .bool false, steps := 3 } := by
          rw [exeval_le_of_num (exeval_var_of_some hlow) (exeval_var_of_some hhigh)]
          simp [show ¬(low ≤ high) by omega]
        rw [run_binarysearchLoop_of_false (.var "key") (.var "lst") hcond
          (Value.isTruthy_bool false)]
        simp; omega
      · have hle : low ≤ high := by omega
        have hcond : exeval (.le (.var "low") (.var "high")) true vars =
            { ok := true, val := .bool true, steps := 3 } := by
          rw [exeval_le_of_num (exeval_var_of_some hlow) (exeval_var_of_some hhigh)]
          simp [hle]
        rw [run_binarysearchLoop_of_true (.var "key") (.var "lst") hcond
          (Value.isTruthy_bool true)]
        dsimp only
        have hlf : IsFreshSearchExpr (.var "lst") := isFreshSearchExpr_var (by decide) (by decide)
          (by decide) (by decide)
        have hmidStep := binarysearch_mid_assign_and_ind (.var "lst") hlf
          (exeval_var_of_some hlst) hlow hhigh hlo hle hhi (1 + steps + 3) c'
        rcases hmidStep with ⟨hassignMid, hind₁, hmid₁, hlow₁, hhigh₁⟩
        set newmid := (low + high) / 2
        let vars₁ := storeEnv "mid" (.num newmid) vars
        have hmid_idx : newmid.toNat < xs.length := by omega
        have hlst₁ : lookupEnv "lst" vars₁ = some (.list xs) := by
          simpa [vars₁, lookupEnv_storeEnv_of_ne (show "lst" ≠ "mid" by decide)] using hlst
        rw [run_binarysearchLoopBody_eq (.var "key") (.var "lst") hassignMid]
        by_cases hvalid :
            (∃ q : ℚ, lookupEnv "key" vars₁ = some (.num q)) ∧
              (∃ v : ℚ, (xs[newmid.toNat]'hmid_idx) = .num v)
        · obtain ⟨⟨q, hkey₁⟩, ⟨v, hv⟩⟩ := hvalid
          have hind₁' : exeval (.ind (.var "mid") (.var "lst")) true vars₁ =
              { ok := true, val := .num v, steps := 3 } := by
            rw [hind₁, hv]
          have heq_test := exeval_eq_of_num (exeval_var_of_some hkey₁) hind₁'
          have hlt_test := exeval_lt_of_num (exeval_var_of_some hkey₁) hind₁'
          by_cases hqv : q = v
          · have hret_ne : Status.returned ≠ .ok := by decide
            rw [run_ifElse_of_true heq_test (by simp [hqv]),
              run_ret_of_ok (exeval_var_of_some hmid₁), run_of_ne_ok _ hret_ne]
            have hw_pos : 0 < (high - low + 1).toNat := by omega
            have hlog_pos : 1 ≤ acl2Log2 (high - low + 1).toNat := acl2Log2_pos hw_pos
            dsimp only
            omega
          · rw [run_ifElse_of_false heq_test (by simp [hqv])]
            by_cases hqlt : q < v
            · have hhigh_sub : exeval (.sub (.var "mid") (.lit (.num 1))) true vars₁ =
                  { ok := true, val := .num ((newmid - 1 : ℤ) : ℚ), steps := 3 } := by
                rw [exeval_sub_of_num (exeval_var_of_some hmid₁) (exeval_lit (.num 1) vars₁)]
                push_cast; rfl
              rw [run_ifElse_of_true hlt_test (by simp [hqlt]), run_assignVar_of_ok hhigh_sub]
              have hw_pos : 0 < (high - low + 1).toNat := by omega
              have hw'_le : (newmid - 1 - low + 1).toNat ≤ (high - low + 1).toNat / 2 := by
                have : newmid = (low + high) / 2 := rfl
                omega
              have ih' := binarysearchLoop_steps_le_unconditional_aux
                (newmid - 1 - low + 1).toNat low (newmid - 1) xs
                (storeEnv "high" (.num ((newmid - 1 : ℤ) : ℚ)) vars₁) (steps + 26) c'
                rfl hlo (by omega)
                (by rw [lookupEnv_storeEnv_of_ne (show "lst" ≠ "high" by decide)]; exact hlst₁)
                (by rw [lookupEnv_storeEnv_of_ne (show "low" ≠ "high" by decide)]; exact hlow₁)
                (lookupEnv_storeEnv_self _ _ _)
              have hmono : acl2Log2 (newmid - 1 - low + 1).toNat ≤
                  acl2Log2 ((high - low + 1).toNat / 2) := acl2Log2_mono hw'_le
              rw [acl2Log2_of_pos hw_pos]
              dsimp only
              rw [show 1 + 3 + (1 + (1 + (1 + steps + 3 + 6) + (1 + 1 + 3)) + (1 + 1 + 3)) =
                steps + 26 by omega]
              exact le_trans ih' (by omega)
            · have hlow_add : exeval (.add (.var "mid") (.lit (.num 1))) true vars₁ =
                  { ok := true, val := .num ((newmid + 1 : ℤ) : ℚ), steps := 3 } := by
                rw [exeval_add_of_num (exeval_var_of_some hmid₁) (exeval_lit (.num 1) vars₁)]
                push_cast; rfl
              rw [run_ifElse_of_false hlt_test (by simp [hqlt]), run_assignVar_of_ok hlow_add]
              have hw_pos : 0 < (high - low + 1).toNat := by omega
              have hw'_le : (high - (newmid + 1) + 1).toNat ≤ (high - low + 1).toNat / 2 := by
                have : newmid = (low + high) / 2 := rfl
                omega
              have ih' := binarysearchLoop_steps_le_unconditional_aux
                (high - (newmid + 1) + 1).toNat (newmid + 1) high xs
                (storeEnv "low" (.num ((newmid + 1 : ℤ) : ℚ)) vars₁) (steps + 26) c'
                rfl (by omega) hhi
                (by rw [lookupEnv_storeEnv_of_ne (show "lst" ≠ "low" by decide)]; exact hlst₁)
                (lookupEnv_storeEnv_self _ _ _)
                (by rw [lookupEnv_storeEnv_of_ne (show "high" ≠ "low" by decide)]; exact hhigh₁)
              have hmono : acl2Log2 (high - (newmid + 1) + 1).toNat ≤
                  acl2Log2 ((high - low + 1).toNat / 2) := acl2Log2_mono hw'_le
              rw [acl2Log2_of_pos hw_pos]
              dsimp only
              rw [show 1 + 3 + (1 + (1 + (1 + steps + 3 + 6) + (1 + 1 + 3)) + (1 + 1 + 3)) =
                steps + 26 by omega]
              exact le_trans ih' (by omega)
        · have hnot_ok : (exeval (.eq (.var "key") (.ind (.var "mid") (.var "lst"))) true
              vars₁).ok = false := by
            refine exeval_eq_of_not_ok ?_
            rintro ⟨q, v, hok₁, hqv, -, hvx⟩
            rw [hind₁] at hvx
            dsimp only at hvx
            rcases hkey₁ : lookupEnv "key" vars₁ with _ | vkey
            · have h1 := exeval_var_of_none hkey₁
              rw [h1] at hok₁
              simp at hok₁
            · have h1 := exeval_var_of_some hkey₁
              rw [h1] at hqv
              dsimp only at hqv
              subst hqv
              exact hvalid ⟨⟨q, hkey₁⟩, ⟨v, hvx⟩⟩
          have herr_ne : Status.error ≠ .ok := by decide
          rw [run_ifElse_of_not_ok hnot_ok]
          simp only [runError_status, runError_vars, runError_steps]
          rw [run_of_ne_ok _ herr_ne]
          simp

/-- Unconditional worst-case step bound for `binarysearch`: for ANY variable environment `vars`
binding `"lst"` to a list `xs` (without sortedness, clock, or key-type assumptions) and ANY clock
`count`, execution takes at most `13 + 26 * acl2Log2 xs.length` steps. -/
theorem binarysearch_steps_le_unconditional (vars : Env) (count : ℕ) (xs : List Value)
    (hlst : lookupEnv "lst" vars = some (.list xs)) :
    (run (binarysearch (.var "key") (.var "lst")) .ok vars 0 count).steps ≤
      13 + 26 * acl2Log2 xs.length := by
  cases count with
  | zero => simp
  | succ c =>
    have hlf : IsFreshSearchExpr (.var "lst") := isFreshSearchExpr_var (by decide) (by decide)
      (by decide) (by decide)
    rw [run_binarysearch_eq (.var "key") (.var "lst") hlf (exeval_var_of_some hlst)
      (Nat.succ_pos c)]
    dsimp only
    let vars₀ := storeEnv "high" (.num (((xs.length : ℤ) - 1 : ℤ) : ℚ))
      (storeEnv "low" (.num 0) vars)
    have hlst₀ : lookupEnv "lst" vars₀ = some (.list xs) := by
      simpa [vars₀, lookupEnv_storeEnv_of_ne (show "lst" ≠ "high" by decide),
        lookupEnv_storeEnv_of_ne (show "lst" ≠ "low" by decide)] using hlst
    have hlow₀ : lookupEnv "low" vars₀ = some (.num 0) := by
      simp [vars₀, lookupEnv_storeEnv_of_ne (show "low" ≠ "high" by decide)]
    have hhigh₀ : lookupEnv "high" vars₀ = some (.num (((xs.length : ℤ) - 1 : ℤ) : ℚ)) := by
      simp [vars₀]
    have hloop := binarysearchLoop_steps_le_unconditional_aux
      ((xs.length : ℤ) - 1 - 0 + 1).toNat 0 ((xs.length : ℤ) - 1) xs vars₀ 7 c.succ
      rfl le_rfl (by omega) hlst₀ hlow₀ hhigh₀
    simp only [Int.sub_zero, Int.sub_add_cancel, Int.toNat_natCast] at hloop
    dsimp only [vars₀] at hloop
    split_ifs with hok
    · dsimp only
      omega
    · exact le_trans hloop (by omega)

/-- Hypothesis-free worst-case step bound for `binarysearch` over arbitrary environments `vars`
and clocks `count`. When `"lst"` is absent or not a list, execution terminates in `.error` with
`0` steps. -/
theorem binarysearch_steps_le_all (vars : Env) (count : ℕ) :
    (run (binarysearch (.var "key") (.var "lst")) .ok vars 0 count).steps ≤
      13 + 26 * acl2Log2 ((lookupEnv "lst" vars).elim 0 Value.len) := by
  cases h : lookupEnv "lst" vars with
  | none =>
    cases count with
    | zero => simp
    | succ c =>
      have hlf : IsFreshSearchExpr (.var "lst") := isFreshSearchExpr_var (by decide) (by decide)
        (by decide) (by decide)
      have hnot : ¬ ∃ xs : List Value,
          (exeval (.var "lst") true vars).ok = true ∧
            (exeval (.var "lst") true vars).val = .list xs := by
        rw [exeval_var_of_none h]
        rintro ⟨xs, hok, _⟩
        simp at hok
      rw [(run_binarysearch_of_not_list (.var "key") (.var "lst") hlf hnot (Nat.succ_pos c)).2]
      exact Nat.zero_le _
  | some v =>
    cases v with
    | list xs =>
      simpa using binarysearch_steps_le_unconditional vars count xs h
    | num q =>
      cases count with
      | zero => simp
      | succ c =>
        have hlf : IsFreshSearchExpr (.var "lst") := isFreshSearchExpr_var (by decide) (by decide)
          (by decide) (by decide)
        have hnot : ¬ ∃ xs : List Value,
            (exeval (.var "lst") true vars).ok = true ∧
              (exeval (.var "lst") true vars).val = .list xs := by
          rw [exeval_var_of_some h]
          rintro ⟨xs, _, hv⟩
          cases hv
        rw [(run_binarysearch_of_not_list (.var "key") (.var "lst") hlf hnot (Nat.succ_pos c)).2]
        exact Nat.zero_le _
    | bool b =>
      cases count with
      | zero => simp
      | succ c =>
        have hlf : IsFreshSearchExpr (.var "lst") := isFreshSearchExpr_var (by decide) (by decide)
          (by decide) (by decide)
        have hnot : ¬ ∃ xs : List Value,
            (exeval (.var "lst") true vars).ok = true ∧
              (exeval (.var "lst") true vars).val = .list xs := by
          rw [exeval_var_of_some h]
          rintro ⟨xs, _, hv⟩
          cases hv
        rw [(run_binarysearch_of_not_list (.var "key") (.var "lst") hlf hnot (Nat.succ_pos c)).2]
        exact Nat.zero_le _
    | sym s =>
      cases count with
      | zero => simp
      | succ c =>
        have hlf : IsFreshSearchExpr (.var "lst") := isFreshSearchExpr_var (by decide) (by decide)
          (by decide) (by decide)
        have hnot : ¬ ∃ xs : List Value,
            (exeval (.var "lst") true vars).ok = true ∧
              (exeval (.var "lst") true vars).val = .list xs := by
          rw [exeval_var_of_some h]
          rintro ⟨xs, _, hv⟩
          cases hv
        rw [(run_binarysearch_of_not_list (.var "key") (.var "lst") hlf hnot (Nat.succ_pos c)).2]
        exact Nat.zero_le _

/-- Main logarithmic complexity theorem `binarysearch-logarithmic-lemma` from Section 4.2
(, Figure 8, lines 901–913), with explicit witnesses `c = 51` and `n₀ = 26`,
established via functional correctness and the iterative-to-recursive bridge theorems. -/
theorem binarysearch_logarithmic_lemma (vars : Env) (count : ℕ) (q : ℚ) (qs : List ℚ)
    (hkey : lookupEnv "key" vars = some (.num q))
    (hlst : lookupEnv "lst" vars = some (.list (qs.map .num)))
    (hsorted : qs.SortedLE)
    (hnotTimedOut : (run (binarysearch (.var "key") (.var "lst")) .ok vars 0 count).status ≠
      .timedOut) :
    FunctionLogarithmic2 (binarysearch (.var "key") (.var "lst"))
      (.list (qs.map .num)) vars count := by
  refine (functionLogarithmic2_iff _ _ _ _).mpr
    ⟨51, 26, by decide, by decide, (functionLogarithmic1_iff _ _ _ _ _ _).mpr fun n hn hn26 ↦ ?_⟩
  have hn_eq : n = qs.length := by simpa using hn
  subst hn_eq
  have hne : qs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlog_pos : 1 ≤ acl2Log2 qs.length := acl2Log2_pos (by omega)
  have hkf : IsFreshSearchExpr (.var "key") := isFreshSearchExpr_var (by decide) (by decide)
    (by decide) (by decide)
  have hlf : IsFreshSearchExpr (.var "lst") := isFreshSearchExpr_var (by decide) (by decide)
    (by decide) (by decide)
  by_cases hmem : q ∈ qs
  · have hs := recursiveBSHelper_success_of_mem hsorted hmem
    obtain ⟨endmid, _, hrun⟩ := binarysearch_returning_bridge (.var "key") (.var "lst")
      hkf hlf (exeval_var_of_some hkey) (exeval_var_of_some hlst) hnotTimedOut hs
    have hcalls := recursiveBSHelper_succ_calls_le hs
    simp only [Int.sub_zero, Int.sub_add_cancel, Int.toNat_natCast] at hcalls
    rw [hrun]
    dsimp only
    omega
  · have hns := recursiveBSHelper_not_success_of_notMem hmem
    obtain ⟨endmid, _, hrun⟩ := binarysearch_nonreturning_bridge (.var "key") (.var "lst")
      hkf hlf (exeval_var_of_some hkey) (exeval_var_of_some hlst) hnotTimedOut hns hne
    have hcalls := recursiveBSHelper_calls_le q qs 0 none ((qs.length : ℤ) - 1)
    simp only [Int.sub_zero, Int.sub_add_cancel, Int.toNat_natCast] at hcalls
    rw [hrun]
    dsimp only
    omega

/-- Non-vacuity witness for `binarysearch_logarithmic_lemma`: exhibits a concrete sorted list
of length `32 ≥ 26` satisfying every hypothesis simultaneously (including non-timeout and
`n₀ = 26 ≤ qs.length`), and derives both `FunctionLogarithmic2` and the concrete step bound. -/
theorem binarysearch_logarithmic_nonvacuity :
    let qs : List ℚ := (List.range 32).map (fun k : ℕ ↦ (k : ℚ))
    let vars : Env := [("key", .num 13), ("lst", .list (qs.map .num))]
    26 ≤ qs.length ∧
      lookupEnv "key" vars = some (.num 13) ∧
      lookupEnv "lst" vars = some (.list (qs.map .num)) ∧
      qs.SortedLE ∧
      (run (binarysearch (.var "key") (.var "lst")) .ok vars 0 10).status ≠ .timedOut ∧
      FunctionLogarithmic2 (binarysearch (.var "key") (.var "lst"))
        (.list (qs.map .num)) vars 10 := by
  intro qs vars
  have hlen : qs.length = 32 := by simp [qs]
  have hkey : lookupEnv "key" vars = some (.num 13) := by simp [vars]
  have hlst : lookupEnv "lst" vars = some (.list (qs.map .num)) := by simp [vars]
  have hsorted : qs.SortedLE := by
    rw [List.sortedLE_iff_pairwise]
    exact (List.pairwise_lt_range.imp fun h ↦ Nat.le_of_lt h).map _ fun _ _ h ↦
      Nat.cast_le.mpr h
  have hkf : IsFreshSearchExpr (.var "key") := isFreshSearchExpr_var (by decide) (by decide)
    (by decide) (by decide)
  have hlf : IsFreshSearchExpr (.var "lst") := isFreshSearchExpr_var (by decide) (by decide)
    (by decide) (by decide)
  have hnt : (run (binarysearch (.var "key") (.var "lst")) .ok vars 0 10).status ≠ .timedOut := by
    rw [(binarysearch_bridge (.var "key") (.var "lst") hkf hlf
      (exeval_var_of_some hkey) (exeval_var_of_some hlst) 10).1]
    have hcalls := recursiveBSHelper_calls_le (13 : ℚ) qs 0 none ((qs.length : ℤ) - 1)
    simp only [Int.sub_zero, Int.sub_add_cancel, Int.toNat_natCast] at hcalls
    have hlog32 : acl2Log2 qs.length = 6 := by
      rw [hlen, acl2Log2_eq_size]
      decide
    omega
  exact ⟨by omega, hkey, hlst, hsorted, hnt,
    binarysearch_logarithmic_lemma vars 10 13 qs hkey hlst hsorted hnt⟩

/-- Uniform logarithmic complexity: the constants `c = 51` and `n₀ = 26` do not depend on `vars`,
`count`, or `qs`. -/
theorem binarysearch_logarithmic_uniform :
    ∃ c n₀ : ℕ, 0 < c ∧ 0 < n₀ ∧
      ∀ (vars : Env) (count : ℕ) (qs : List ℚ),
        lookupEnv "lst" vars = some (.list (qs.map .num)) →
        n₀ ≤ qs.length →
        (run (binarysearch (.var "key") (.var "lst")) .ok vars 0 count).steps ≤
          c * acl2Log2 qs.length := by
  refine ⟨51, 26, by decide, by decide, fun vars count qs hlst hn ↦ ?_⟩
  have hsteps := binarysearch_steps_le_unconditional vars count (qs.map .num) hlst
  simp only [List.length_map] at hsteps
  have hlog : 1 ≤ acl2Log2 qs.length := acl2Log2_pos (by omega)
  omega

/-- Worst-case step bound `13 + 26 * acl2Log2 n` for `binarysearch` on lists of length `n`. -/
def worstCaseBinarySearchSteps (n : ℕ) : ℕ :=
  13 + 26 * acl2Log2 n

/-- Every `binarysearch` execution on a list of length `xs.length` finishes within
`worstCaseBinarySearchSteps xs.length` steps. -/
theorem binarysearch_steps_le_worstCase (vars : Env) (count : ℕ) (xs : List Value)
    (hlst : lookupEnv "lst" vars = some (.list xs)) :
    (run (binarysearch (.var "key") (.var "lst")) .ok vars 0 count).steps ≤
      worstCaseBinarySearchSteps xs.length := by
  exact binarysearch_steps_le_unconditional vars count xs hlst

/-- Asymptotic complexity theorem in Mathlib's `Asymptotics.IsBigO` (`=O[atTop]`):
worst-case `binarysearch` step count is `O(log₂ n)` (, lines 95–98,
124–126). -/
theorem worstCaseBinarySearchSteps_isBigO :
    (fun n : ℕ ↦ (worstCaseBinarySearchSteps n : ℝ)) =O[atTop] fun n ↦ Real.logb 2 n := by
  have h1 : (fun n : ℕ ↦ (worstCaseBinarySearchSteps n : ℝ)) =O[atTop]
      fun n ↦ (acl2Log2 n : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 39 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog : 1 ≤ acl2Log2 n := acl2Log2_pos hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hnat : worstCaseBinarySearchSteps n ≤ 39 * acl2Log2 n := by
      simp only [worstCaseBinarySearchSteps]; omega
    exact_mod_cast hnat
  exact h1.trans acl2Log2_isBigO_logb

/-- Asymptotic cost bound in `CslibFrontier`'s canonical `Cslib.CostIsBigO` carrier:
the step count of `binarysearch` over arbitrary environments and clocks `(vars, count) : Env × ℕ`
is `O(log₂ n)` in the length of `"lst"`. -/
theorem binarysearch_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ Real.logb 2 n)
      (fun p : Env × ℕ ↦ (lookupEnv "lst" p.1).elim 0 Value.len)
      (fun p ↦ (run (binarysearch (.var "key") (.var "lst")) .ok p.1 0 p.2).steps) :=
  costIsBigO_logb_of_le_add_mul_acl2Log2 13 26 fun p ↦ binarysearch_steps_le_all p.1 p.2

end Papers.arxiv_2205_11700
