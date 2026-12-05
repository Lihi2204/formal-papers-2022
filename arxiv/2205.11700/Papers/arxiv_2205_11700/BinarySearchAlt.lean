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

public import Papers.arxiv_2205_11700.BinarySearch

/-!
# Alternative Binary Search Variant and Path-Dependent Step Complexity

This module formalizes Section 4.3 (`Subtleties of this Approach`) of William D. Young, *Modeling
Asymptotic Complexity Using ACL2* (`arXiv:2205.11700`), modeling the alternative branch order
(`binarysearchAlt`) that tests `key < lst[mid]` before `key == lst[mid]`, proving functional
equivalence to `recursiveBS2`, path-dependent exact step counts (`20` vs `26` steps per left vs
right half choice), explicit path-dependence counterexamples relative to `binarysearch`, the
logarithmic complexity theorem (`binarysearchAlt_logarithmic_lemma`), and the `Cslib.CostIsBigO`
bound (`binarysearchAlt_costIsBigO`).

## Main definitions

- **Alternative program (Section 4.3, lines 949–956)**:
  `Papers.arxiv_2205_11700.binarysearchAltLoopBody`,
  `Papers.arxiv_2205_11700.binarysearchAltLoop`,
  `Papers.arxiv_2205_11700.binarysearchAlt`.
- **Path-tracking recursive model**:
  `Papers.arxiv_2205_11700.BSAltState`, `Papers.arxiv_2205_11700.BSAltState.calls`,
  `Papers.arxiv_2205_11700.recursiveBSAltHelper`,
  `Papers.arxiv_2205_11700.recursiveBSAlt`,
  `Papers.arxiv_2205_11700.worstCaseBinarySearchAltSteps`.

## Main results

- `Papers.arxiv_2205_11700.recursiveBSAltHelper_eq_bsState`,
  `Papers.arxiv_2205_11700.recursiveBSAlt_eq_recursiveBS2`: exact functional equivalence with
  `recursiveBSHelper` and `recursiveBS2`.
- `Papers.arxiv_2205_11700.binarysearchAlt_bridge`,
  `Papers.arxiv_2205_11700.binarysearchAlt_correct`,
  `Papers.arxiv_2205_11700.binarysearchAlt_path_dependence`: path-dependent bridge, correctness,
  and explicit contrast with `binarysearch`.
- `Papers.arxiv_2205_11700.binarysearchAlt_steps_le_unconditional`,
  `Papers.arxiv_2205_11700.binarysearchAlt_steps_le_all`,
  `Papers.arxiv_2205_11700.binarysearchAlt_logarithmic_lemma`,
  `Papers.arxiv_2205_11700.binarysearchAlt_logarithmic_nonvacuity`,
  `Papers.arxiv_2205_11700.worstCaseBinarySearchAltSteps_isBigO`,
  `Papers.arxiv_2205_11700.binarysearchAlt_costIsBigO`.

## Source correspondence

- `modeling-asymptotic-complexity-in-acl2.tex`,
  Section 4.3 (, lines 930–966): `binarysearchAlt`,
  `binarysearchAlt_bridge`, `binarysearchAlt_path_dependence`,
  `binarysearchAlt_logarithmic_lemma`, and `binarysearchAlt_costIsBigO`.
-/

public section

open Filter

namespace Papers.arxiv_2205_11700

/-- Alternative loop body from Section 4.3 (lines 949–956), testing `key < lst[mid]` before
`key == lst[mid]`. -/
def binarysearchAltLoopBody (keyExpr lstExpr : Expr) : Stmt :=
  .seq (Stmt.assignVar "mid" (.idiv (.add (.var "low") (.var "high")) (.lit (.num 2))))
    (.ifElse (.lt keyExpr (.ind (.var "mid") lstExpr))
      (Stmt.assignVar "high" (.sub (.var "mid") (.lit (.num 1))))
      (.ifElse (.eq keyExpr (.ind (.var "mid") lstExpr))
        (.ret (.var "mid"))
        (Stmt.assignVar "low" (.add (.var "mid") (.lit (.num 1))))))

/-- `while` loop statement for the alternative branch-ordered binary search. -/
def binarysearchAltLoop (keyExpr lstExpr : Expr) : Stmt :=
  .while (.le (.var "low") (.var "high")) (binarysearchAltLoopBody keyExpr lstExpr)

/-- Full alternative imperative binary search program (`binarysearchAlt`), differing from
`binarysearch` only in testing `key < lst[mid]` before `key == lst[mid]`. -/
def binarysearchAlt (keyExpr lstExpr : Expr) : Stmt :=
  binarysearchSeqnInit lstExpr (binarysearchAltLoop keyExpr lstExpr)

private theorem binarysearchAltLoopBody_def (keyExpr lstExpr : Expr) :
    binarysearchAltLoopBody keyExpr lstExpr =
      .seq (Stmt.assignVar "mid" (.idiv (.add (.var "low") (.var "high")) (.lit (.num 2))))
        (.ifElse (.lt keyExpr (.ind (.var "mid") lstExpr))
          (Stmt.assignVar "high" (.sub (.var "mid") (.lit (.num 1))))
          (.ifElse (.eq keyExpr (.ind (.var "mid") lstExpr))
            (.ret (.var "mid"))
            (Stmt.assignVar "low" (.add (.var "mid") (.lit (.num 1)))))) :=
  rfl

private theorem binarysearchAltLoop_def (keyExpr lstExpr : Expr) :
    binarysearchAltLoop keyExpr lstExpr =
      .while (.le (.var "low") (.var "high")) (binarysearchAltLoopBody keyExpr lstExpr) :=
  rfl

private theorem binarysearchAlt_def (keyExpr lstExpr : Expr) :
    binarysearchAlt keyExpr lstExpr =
      binarysearchSeqnInit lstExpr (binarysearchAltLoop keyExpr lstExpr) :=
  rfl

/-- Six-tuple state `(success, low, mid, high, leftCalls, rightCalls)` tracking lower-half vs
upper-half branch selections in `recursiveBSAltHelper`. -/
@[ext]
structure BSAltState where
  /-- Whether `key` was found at index `mid`. -/
  success : Bool
  /-- Final lower bound. -/
  low : ℤ
  /-- Midpoint evaluated on the last iteration, or `none` if the loop never entered. -/
  mid : Option ℤ
  /-- Final upper bound. -/
  high : ℤ
  /-- Number of lower-half choices (`key < lst[mid]`, `20` steps per iteration). -/
  leftCalls : ℕ
  /-- Number of upper-half choices (`lst[mid] < key`, `26` steps per iteration). -/
  rightCalls : ℕ
  deriving DecidableEq

/-- Total number of non-returning recursive calls (`leftCalls + rightCalls`). -/
abbrev BSAltState.calls (s : BSAltState) : ℕ :=
  s.leftCalls + s.rightCalls

/-- Recursive model of `binarysearchAlt` tracking lower-half (`leftCalls`) and upper-half
(`rightCalls`) branch counts separately. -/
def recursiveBSAltHelper
    (key : ℚ) (lst : List ℚ) (low : ℤ) (mid : Option ℤ) (high : ℤ)
    (leftCalls rightCalls : ℕ) : BSAltState :=
  if high < low ∨ low < 0 then
    { success := false, low := low, mid := mid, high := high,
      leftCalls := leftCalls, rightCalls := rightCalls }
  else
    let newmid := (low + high) / 2
    match lst[newmid.toNat]? with
    | none =>
      { success := false, low := low, mid := mid, high := high,
        leftCalls := leftCalls, rightCalls := rightCalls }
    | some v =>
      if key < v then
        recursiveBSAltHelper key lst low (some newmid) (newmid - 1)
          (leftCalls + 1) rightCalls
      else if key = v then
        { success := true, low := low, mid := some newmid, high := high,
          leftCalls := leftCalls, rightCalls := rightCalls }
      else
        recursiveBSAltHelper key lst (newmid + 1) (some newmid) high
          leftCalls (rightCalls + 1)
termination_by (high - low + 1).toNat

/-- Equation unfolding lemma for `recursiveBSAltHelper`. -/
theorem recursiveBSAltHelper_unfold
    (key : ℚ) (lst : List ℚ) (low : ℤ) (mid : Option ℤ) (high : ℤ)
    (leftCalls rightCalls : ℕ) :
    recursiveBSAltHelper key lst low mid high leftCalls rightCalls =
      if high < low ∨ low < 0 then
        { success := false, low := low, mid := mid, high := high,
          leftCalls := leftCalls, rightCalls := rightCalls }
      else
        let newmid := (low + high) / 2
        match lst[newmid.toNat]? with
        | none =>
          { success := false, low := low, mid := mid, high := high,
            leftCalls := leftCalls, rightCalls := rightCalls }
        | some v =>
          if key < v then
            recursiveBSAltHelper key lst low (some newmid) (newmid - 1)
              (leftCalls + 1) rightCalls
          else if key = v then
            { success := true, low := low, mid := some newmid, high := high,
              leftCalls := leftCalls, rightCalls := rightCalls }
          else
            recursiveBSAltHelper key lst (newmid + 1) (some newmid) high
              leftCalls (rightCalls + 1) := by
  exact recursiveBSAltHelper.eq_def _ _ _ _ _ _ _

/-- Top-level recursive index specification for `binarysearchAlt`. -/
def recursiveBSAlt (key : ℚ) (lst : List ℚ) : ℤ :=
  let res := recursiveBSAltHelper key lst 0 none ((lst.length : ℤ) - 1) 0 0
  if res.success then res.mid.getD (-1) else -1

/-- Shift-invariance of `recursiveBSAltHelper` in `(leftCalls, rightCalls)`. -/
theorem recursiveBSAltHelper_calls_shift (key : ℚ) (lst : List ℚ)
    (low : ℤ) (mid : Option ℤ) (high : ℤ) (lc rc : ℕ) :
    recursiveBSAltHelper key lst low mid high lc rc =
      let base := recursiveBSAltHelper key lst low mid high 0 0
      { base with leftCalls := lc + base.leftCalls, rightCalls := rc + base.rightCalls } := by
  induction hweq : (high - low + 1).toNat using Nat.strong_induction_on
      generalizing low mid high lc rc with
  | ind w ih =>
    rw [recursiveBSAltHelper_unfold, recursiveBSAltHelper_unfold]
    by_cases hnot : high < low ∨ low < 0
    · simp [hnot]
    · simp only [hnot, ↓reduceIte]
      set newmid := (low + high) / 2
      cases hget : lst[newmid.toNat]? with
      | none => simp
      | some v =>
        dsimp only
        by_cases hlt : key < v
        · simp only [hlt, ↓reduceIte]
          have hdec : (newmid - 1 - low + 1).toNat < w := by omega
          have ih₁ := ih _ hdec low (some newmid) (newmid - 1) (lc + 1) rc rfl
          have ih₀ := ih _ hdec low (some newmid) (newmid - 1) 1 0 rfl
          rw [ih₁, ih₀]
          ext <;> simp
          omega
        · by_cases heq : key = v
          · simp [heq]
          · simp only [hlt, heq, ↓reduceIte]
            have hdec : (high - (newmid + 1) + 1).toNat < w := by omega
            have ih₁ := ih _ hdec (newmid + 1) (some newmid) high lc (rc + 1) rfl
            have ih₀ := ih _ hdec (newmid + 1) (some newmid) high 0 1 rfl
            rw [ih₁, ih₀]
            ext <;> simp
            omega

/-- Functional equivalence between `recursiveBSAltHelper` and `recursiveBSHelper`: reordering the
`key < v` and `key = v` branches leaves `success`, `low`, `mid`, `high`, and total `calls`
unchanged. -/
theorem recursiveBSAltHelper_eq_bsState
    (key : ℚ) (lst : List ℚ) (low : ℤ) (mid : Option ℤ) (high : ℤ) (lc rc : ℕ) :
    let res := recursiveBSAltHelper key lst low mid high lc rc
    ({ success := res.success, low := res.low, mid := res.mid, high := res.high,
       calls := res.calls } : BSState) =
      recursiveBSHelper key lst low mid high (lc + rc) := by
  induction hweq : (high - low + 1).toNat using Nat.strong_induction_on
      generalizing low mid high lc rc with
  | ind w ih =>
    rw [recursiveBSAltHelper_unfold, recursiveBSHelper_unfold]
    by_cases hnot : high < low ∨ low < 0
    · simp [hnot]
    · simp only [hnot, ↓reduceIte]
      set newmid := (low + high) / 2
      cases hget : lst[newmid.toNat]? with
      | none => simp
      | some v =>
        dsimp only
        by_cases heq : key = v
        · simp [heq]
        · by_cases hlt : key < v
          · simp only [heq, hlt, ↓reduceIte]
            have hdec : (newmid - 1 - low + 1).toNat < w := by omega
            have ih' := ih _ hdec low (some newmid) (newmid - 1) (lc + 1) rc rfl
            simpa [Nat.add_right_comm lc rc 1] using ih'
          · simp only [heq, hlt, ↓reduceIte]
            have hdec : (high - (newmid + 1) + 1).toNat < w := by omega
            have ih' := ih _ hdec (newmid + 1) (some newmid) high lc (rc + 1) rfl
            simpa [Nat.add_assoc lc rc 1] using ih'

/-- Exact functional equivalence between `recursiveBSAlt` and `recursiveBS2`. -/
theorem recursiveBSAlt_eq_recursiveBS2 (key : ℚ) (lst : List ℚ) :
    recursiveBSAlt key lst = recursiveBS2 key lst := by
  rw [← recursiveBS_eq_recursiveBS2]
  have h := recursiveBSAltHelper_eq_bsState key lst 0 none ((lst.length : ℤ) - 1) 0 0
  have hs : (recursiveBSAltHelper key lst 0 none ((lst.length : ℤ) - 1) 0 0).success =
      (recursiveBSHelper key lst 0 none ((lst.length : ℤ) - 1) 0).success :=
    congrArg BSState.success h
  have hm : (recursiveBSAltHelper key lst 0 none ((lst.length : ℤ) - 1) 0 0).mid =
      (recursiveBSHelper key lst 0 none ((lst.length : ℤ) - 1) 0).mid :=
    congrArg BSState.mid h
  by_cases hsucc : (recursiveBSHelper key lst 0 none ((lst.length : ℤ) - 1) 0).success = true
  · obtain ⟨m, hm'⟩ := recursiveBSHelper_mid_isSome_of_success hsucc
    rw [recursiveBS_eq_of_success hsucc hm']
    simp [recursiveBSAlt, hs, hm, hsucc, hm']
  · have hsucc_f : (recursiveBSHelper key lst 0 none ((lst.length : ℤ) - 1) 0).success =
        false := by
      cases h' : (recursiveBSHelper key lst 0 none ((lst.length : ℤ) - 1) 0).success <;> simp_all
    rw [recursiveBS_eq_of_not_success hsucc_f]
    simp [recursiveBSAlt, hs, hsucc_f]

private theorem recursiveBSAltHelper_mid_isSome_of_le (key : ℚ) (lst : List ℚ)
    (low : ℤ) (mid : Option ℤ) (high : ℤ) (lc rc : ℕ)
    (hlo : 0 ≤ low) (hle : low ≤ high) (hhi : high < lst.length) :
    ∃ m : ℤ, (recursiveBSAltHelper key lst low mid high lc rc).mid = some m := by
  have hm : (recursiveBSAltHelper key lst low mid high lc rc).mid =
      (recursiveBSHelper key lst low mid high (lc + rc)).mid :=
    congrArg BSState.mid (recursiveBSAltHelper_eq_bsState key lst low mid high lc rc)
  rw [hm]
  exact recursiveBSHelper_mid_isSome_of_le key lst low mid high (lc + rc) hlo hle hhi

private theorem recursiveBSAltHelper_mid_isSome_of_success {key : ℚ} {lst : List ℚ}
    {low : ℤ} {mid : Option ℤ} {high : ℤ} {lc rc : ℕ}
    (hs : (recursiveBSAltHelper key lst low mid high lc rc).success = true) :
    ∃ m : ℤ, (recursiveBSAltHelper key lst low mid high lc rc).mid = some m := by
  have h := recursiveBSAltHelper_eq_bsState key lst low mid high lc rc
  have hs_eq := congrArg BSState.success h
  have hm_eq := congrArg BSState.mid h
  dsimp only at hs_eq hm_eq
  have hs' : (recursiveBSHelper key lst low mid high (lc + rc)).success = true :=
    hs_eq ▸ hs
  rw [hm_eq]
  exact recursiveBSHelper_mid_isSome_of_success hs'

private theorem binarysearchAltLoopBody_step_eq (keyExpr lstExpr : Expr)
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
    run (binarysearchAltLoopBody keyExpr lstExpr) .ok vars steps (count + 1) =
      if q < v then
        { status := .ok, vars := storeEnv "high" (.num ((newmid - 1 : ℤ) : ℚ)) vars₁,
          steps := steps + 16 }
      else if q = v then
        { status := .returned, vars := storeEnv "result" (.num newmid) vars₁,
          steps := steps + 20 }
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
  have hlt_test := exeval_lt_of_num hkey₁ hind₁'
  have heq_test := exeval_eq_of_num hkey₁ hind₁'
  rw [binarysearchAltLoopBody_def, run_seq_of_ok hassignMid]
  by_cases hqlt : q < v
  · have hhigh_sub : exeval (.sub (.var "mid") (.lit (.num 1))) true vars₁ =
        { ok := true, val := .num ((newmid - 1 : ℤ) : ℚ), steps := 3 } := by
      rw [exeval_sub_of_num (exeval_var_of_some hmid₁) (exeval_lit (.num 1) vars₁)]
      push_cast; rfl
    rw [run_ifElse_of_true hlt_test (by simp [hqlt]), run_assignVar_of_ok hhigh_sub]
    simp only [hqlt, ↓reduceIte]
    push_cast; congr 1; omega
  · rw [run_ifElse_of_false hlt_test (by simp [hqlt])]
    by_cases hqv : q = v
    · rw [run_ifElse_of_true heq_test (by simp [hqv]), run_ret_of_ok (exeval_var_of_some hmid₁)]
      simp only [hqv, lt_irrefl, ↓reduceIte]
      congr 1; omega
    · have hlow_add : exeval (.add (.var "mid") (.lit (.num 1))) true vars₁ =
          { ok := true, val := .num ((newmid + 1 : ℤ) : ℚ), steps := 3 } := by
        rw [exeval_add_of_num (exeval_var_of_some hmid₁) (exeval_lit (.num 1) vars₁)]
        push_cast; rfl
      rw [run_ifElse_of_false heq_test (by simp [hqv]), run_assignVar_of_ok hlow_add]
      simp only [hqlt, hqv, ↓reduceIte]
      push_cast; congr 1; omega

private theorem binarysearchAltLoop_bridge_aux (keyExpr lstExpr : Expr)
    (hkf : IsFreshSearchExpr keyExpr) (hlf : IsFreshSearchExpr lstExpr)
    (q : ℚ) (qs : List ℚ) :
    ∀ (w : ℕ) (low : ℤ) (mid : Option ℤ) (high : ℤ) (lc rc : ℕ)
      (vars : Env) (steps count : ℕ),
      w = (high - low + 1).toNat →
      0 ≤ low →
      high < qs.length →
      exeval keyExpr true vars = { ok := true, val := .num q, steps := 1 } →
      exeval lstExpr true vars = { ok := true, val := .list (qs.map .num), steps := 1 } →
      lookupEnv "low" vars = some (.num low) →
      lookupEnv "high" vars = some (.num high) →
      (∀ m, mid = some m → lookupEnv "mid" vars = some (.num m)) →
      let res := recursiveBSAltHelper q qs low mid high lc rc
      (count ≤ res.calls - (lc + rc) →
        (run (binarysearchAltLoop keyExpr lstExpr) .ok vars steps count).status = .timedOut) ∧
      (res.calls - (lc + rc) < count →
        run (binarysearchAltLoop keyExpr lstExpr) .ok vars steps count =
          if res.success then
            { status := .returned,
              vars := match res.mid with
                | some m => storeEnv "result" (.num m)
                    (storeEnv "mid" (.num m) (storeEnv "high" (.num res.high)
                      (storeEnv "low" (.num res.low) vars)))
                | none => vars,
              steps := steps + 24 + 20 * (res.leftCalls - lc) + 26 * (res.rightCalls - rc) }
          else
            { status := .ok,
              vars := match res.mid with
                | some m => storeEnv "mid" (.num m)
                    (storeEnv "high" (.num res.high) (storeEnv "low" (.num res.low) vars))
                | none => vars,
              steps := steps + 4 + 20 * (res.leftCalls - lc) + 26 * (res.rightCalls - rc) })
  | w, low, mid, high, lc, rc, vars, steps, count, hw, hlo, hhi, hkey, hlst, hlow, hhigh, hmid => by
    subst hw
    dsimp only
    by_cases hlt_hl : high < low
    · have hres : recursiveBSAltHelper q qs low mid high lc rc =
          { success := false, low := low, mid := mid, high := high,
            leftCalls := lc, rightCalls := rc } := by
        rw [recursiveBSAltHelper_unfold]; simp [hlt_hl]
      rw [hres]
      simp only [BSAltState.calls, Nat.sub_self, Bool.false_eq_true, ↓reduceIte,
        Nat.mul_zero, Nat.add_zero]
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
          rw [binarysearchAltLoop_def, run_while_of_false hcond (Value.isTruthy_bool false)]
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
      by_cases hqlt : q < qs[newmid.toNat]'hidx
      · have hres : recursiveBSAltHelper q qs low mid high lc rc =
            recursiveBSAltHelper q qs low (some newmid) (newmid - 1) (lc + 1) rc := by
          rw [recursiveBSAltHelper_unfold]
          simp only [hnot, newmid, hget, hqlt, ↓reduceIte]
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
        have hcalls_ge :
            lc + 1 ≤
              (recursiveBSAltHelper q qs low (some newmid) (newmid - 1) (lc + 1) rc).leftCalls ∧
            rc ≤
              (recursiveBSAltHelper q qs low (some newmid) (newmid - 1)
                (lc + 1) rc).rightCalls := by
          rw [recursiveBSAltHelper_calls_shift]; dsimp; omega
        refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
        · cases count with
          | zero => simp
          | succ c' =>
            have ih' := binarysearchAltLoop_bridge_aux keyExpr lstExpr hkf hlf q qs
              ((newmid - 1) - low + 1).toNat low (some newmid) (newmid - 1) (lc + 1) rc
              vars' (steps + 20) c' rfl hlo (by omega) hkey' hlst' hlow' hhigh' hmid'
            rw [binarysearchAltLoop_def, run_while_of_true hcond (Value.isTruthy_bool true)]
            have hbody := binarysearchAltLoopBody_step_eq keyExpr lstExpr hkf hlf hkey hlst hlow
              hhigh hlo hle hhi (1 + steps + 3) c'
            simp only [newmid, hqlt, ↓reduceIte] at hbody
            rw [hbody, show 1 + steps + 3 + 16 = steps + 20 by omega]
            dsimp only
            rw [← binarysearchAltLoop_def]
            rw [hres] at hc
            exact ih'.1 (by simp only [BSAltState.calls] at hc ⊢; omega)
        · cases count with
          | zero => omega
          | succ c' =>
            have ih' := binarysearchAltLoop_bridge_aux keyExpr lstExpr hkf hlf q qs
              ((newmid - 1) - low + 1).toNat low (some newmid) (newmid - 1) (lc + 1) rc
              vars' (steps + 20) c' rfl hlo (by omega) hkey' hlst' hlow' hhigh' hmid'
            rw [binarysearchAltLoop_def, run_while_of_true hcond (Value.isTruthy_bool true)]
            have hbody := binarysearchAltLoopBody_step_eq keyExpr lstExpr hkf hlf hkey hlst hlow
              hhigh hlo hle hhi (1 + steps + 3) c'
            simp only [newmid, hqlt, ↓reduceIte] at hbody
            rw [hbody, show 1 + steps + 3 + 16 = steps + 20 by omega]
            dsimp only
            rw [hres] at hc
            have ih_res := ih'.2 (by simp only [BSAltState.calls] at hc ⊢; omega)
            rw [← binarysearchAltLoop_def, ih_res, hres]
            by_cases hnew : low ≤ newmid - 1
            · obtain ⟨m', hm'⟩ := recursiveBSAltHelper_mid_isSome_of_le q qs low (some newmid)
                (newmid - 1) (lc + 1) rc hlo hnew (by omega)
              split_ifs with hs
              · rw [hm']
                dsimp only [vars']
                rw [normalizeSearchVars_of_high hlo_some hhi_some]
                congr 1; omega
              · rw [hm']
                dsimp only [vars']
                rw [normalizeSearchVars_of_high hlo_some hhi_some]
                congr 1; omega
            · have hres_base :
                  recursiveBSAltHelper q qs low (some newmid) (newmid - 1) (lc + 1) rc =
                  { success := false, low := low, mid := some newmid,
                    high := newmid - 1, leftCalls := lc + 1, rightCalls := rc } := by
                rw [recursiveBSAltHelper_unfold]
                simp only [show newmid - 1 < low ∨ low < 0 by omega, ↓reduceIte]
              rw [hres_base]
              simp only [Bool.false_eq_true, ↓reduceIte]
              dsimp only [vars']
              rw [normalizeSearchVars_of_high hlo_some hhi_some]
              congr 1; omega
      · by_cases hqv : q = qs[newmid.toNat]'hidx
        · have hres : recursiveBSAltHelper q qs low mid high lc rc =
              { success := true, low := low, mid := some newmid, high := high,
                leftCalls := lc, rightCalls := rc } := by
            rw [recursiveBSAltHelper_unfold]
            simp only [hnot, newmid, hget, hqv, lt_irrefl, ↓reduceIte]
          rw [hres]
          simp only [BSAltState.calls, Nat.sub_self, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
          refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
          · obtain rfl : count = 0 := by omega
            simp
          · cases count with
            | zero => omega
            | succ c' =>
              rw [binarysearchAltLoop_def, run_while_of_true hcond (Value.isTruthy_bool true)]
              have hbody := binarysearchAltLoopBody_step_eq keyExpr lstExpr hkf hlf hkey hlst hlow
                hhigh hlo hle hhi (1 + steps + 3) c'
              simp only [newmid, hqv, lt_irrefl, ↓reduceIte] at hbody
              rw [hbody, run_of_ne_ok (.while _ _) (show Status.returned ≠ .ok by decide)]
              dsimp only
              rw [storeEnv_id_of_lookup hlow, storeEnv_id_of_lookup hhigh]
              congr 1; omega
        · have hres : recursiveBSAltHelper q qs low mid high lc rc =
              recursiveBSAltHelper q qs (newmid + 1) (some newmid) high lc (rc + 1) := by
            rw [recursiveBSAltHelper_unfold]
            simp only [hnot, newmid, hget, hqlt, hqv, ↓reduceIte]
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
          have hcalls_ge :
              lc ≤
                (recursiveBSAltHelper q qs (newmid + 1) (some newmid) high lc (rc + 1)).leftCalls ∧
              rc + 1 ≤
                (recursiveBSAltHelper q qs (newmid + 1) (some newmid) high lc
                  (rc + 1)).rightCalls := by
            rw [recursiveBSAltHelper_calls_shift]; dsimp; omega
          refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
          · cases count with
            | zero => simp
            | succ c' =>
              have ih' := binarysearchAltLoop_bridge_aux keyExpr lstExpr hkf hlf q qs
                (high - (newmid + 1) + 1).toNat (newmid + 1) (some newmid) high lc (rc + 1)
                vars' (steps + 26) c' rfl (by omega) hhi hkey' hlst' hlow' hhigh' hmid'
              rw [binarysearchAltLoop_def, run_while_of_true hcond (Value.isTruthy_bool true)]
              have hbody := binarysearchAltLoopBody_step_eq keyExpr lstExpr hkf hlf hkey hlst hlow
                hhigh hlo hle hhi (1 + steps + 3) c'
              simp only [newmid, hqlt, hqv, ↓reduceIte] at hbody
              rw [hbody, show 1 + steps + 3 + 22 = steps + 26 by omega]
              dsimp only
              rw [← binarysearchAltLoop_def]
              rw [hres] at hc
              exact ih'.1 (by simp only [BSAltState.calls] at hc ⊢; omega)
          · cases count with
            | zero => omega
            | succ c' =>
              have ih' := binarysearchAltLoop_bridge_aux keyExpr lstExpr hkf hlf q qs
                (high - (newmid + 1) + 1).toNat (newmid + 1) (some newmid) high lc (rc + 1)
                vars' (steps + 26) c' rfl (by omega) hhi hkey' hlst' hlow' hhigh' hmid'
              rw [binarysearchAltLoop_def, run_while_of_true hcond (Value.isTruthy_bool true)]
              have hbody := binarysearchAltLoopBody_step_eq keyExpr lstExpr hkf hlf hkey hlst hlow
                hhigh hlo hle hhi (1 + steps + 3) c'
              simp only [newmid, hqlt, hqv, ↓reduceIte] at hbody
              rw [hbody, show 1 + steps + 3 + 22 = steps + 26 by omega]
              dsimp only
              rw [hres] at hc
              have ih_res := ih'.2 (by simp only [BSAltState.calls] at hc ⊢; omega)
              rw [← binarysearchAltLoop_def, ih_res, hres]
              by_cases hnew : newmid + 1 ≤ high
              · obtain ⟨m', hm'⟩ := recursiveBSAltHelper_mid_isSome_of_le q qs (newmid + 1)
                  (some newmid) high lc (rc + 1) (by omega) hnew hhi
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
                    recursiveBSAltHelper q qs (newmid + 1) (some newmid) high lc (rc + 1) =
                    { success := false, low := newmid + 1, mid := some newmid,
                      high := high, leftCalls := lc, rightCalls := rc + 1 } := by
                  rw [recursiveBSAltHelper_unfold]
                  simp only [show high < newmid + 1 ∨ newmid + 1 < 0 by omega, ↓reduceIte]
                rw [hres_base]
                simp only [Bool.false_eq_true, ↓reduceIte]
                dsimp only [vars']
                rw [normalizeSearchVars_of_low hlo_some hhi_some]
                congr 1; omega

/-- Path-dependent iterative-to-recursive bridge theorem for `binarysearchAlt` (Section 4.3):
unlike `binarysearch`, each lower-half step (`leftCalls`) costs `20` steps while each upper-half
step (`rightCalls`) costs `26` steps, and returning costs `31` base steps instead of `25`. -/
theorem binarysearchAlt_bridge (keyExpr lstExpr : Expr)
    (hkf : IsFreshSearchExpr keyExpr) (hlf : IsFreshSearchExpr lstExpr)
    {vars : Env} {q : ℚ} {qs : List ℚ}
    (hkey : exeval keyExpr true vars = { ok := true, val := .num q, steps := 1 })
    (hlst : exeval lstExpr true vars = { ok := true, val := .list (qs.map .num), steps := 1 })
    (count : ℕ) :
    let res := recursiveBSAltHelper q qs 0 none ((qs.length : ℤ) - 1) 0 0
    ((run (binarysearchAlt keyExpr lstExpr) .ok vars 0 count).status ≠ .timedOut ↔
        res.calls < count) ∧
      (res.calls < count →
        run (binarysearchAlt keyExpr lstExpr) .ok vars 0 count =
          { status := .returned,
            vars := match res.mid with
              | some m => storeEnv "result" (.num (if res.success then m else -1))
                  (storeEnv "mid" (.num m) (storeEnv "high" (.num res.high)
                    (storeEnv "low" (.num res.low) vars)))
              | none => storeEnv "result" (.num (-1))
                  (storeEnv "high" (.num res.high) (storeEnv "low" (.num res.low) vars)),
            steps := (if res.success then 31 else 13) +
              20 * res.leftCalls + 26 * res.rightCalls }) := by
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
  have hloop := binarysearchAltLoop_bridge_aux keyExpr lstExpr hkf hlf q qs
    ((qs.length : ℤ) - 1 - 0 + 1).toNat 0 none ((qs.length : ℤ) - 1) 0 0 vars₀ 7 count rfl
    le_rfl (by omega) hkey₀ hlst₀ hlow₀ hhigh₀ hmid₀
  dsimp only [Nat.sub_zero, Nat.add_zero] at hloop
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
      · rw [binarysearchAlt_def, binarysearch_seqn_init_run lstExpr
          (binarysearchAltLoop keyExpr lstExpr) hlf hlst hpos] at hnt
        rw [List.length_map] at hnt
        have hto : (run (binarysearchAltLoop keyExpr lstExpr) .ok vars₀ 7 count).status =
            .timedOut := hloop.1 hc
        dsimp only [vars₀] at hto
        dsimp only at hnt
        rw [hto] at hnt
        simp only [reduceCtorEq, ↓reduceIte] at hnt
        exact hnt hto
    · intro hc
      have hpos : 0 < count := lt_of_le_of_lt (Nat.zero_le _) hc
      rw [binarysearchAlt_def, binarysearch_seqn_init_run lstExpr
        (binarysearchAltLoop keyExpr lstExpr) hlf hlst hpos]
      rw [List.length_map]
      rw [hloop.2 hc]
      split_ifs <;> simp
  · intro hc
    have hpos : 0 < count := lt_of_le_of_lt (Nat.zero_le _) hc
    rw [binarysearchAlt_def, binarysearch_seqn_init_run lstExpr
      (binarysearchAltLoop keyExpr lstExpr) hlf hlst hpos]
    rw [List.length_map]
    rw [hloop.2 hc]
    dsimp only [res] at *
    by_cases hs : (recursiveBSAltHelper q qs 0 none ((qs.length : ℤ) - 1) 0 0).success = true
    · simp only [hs, ↓reduceIte]
      obtain ⟨m, hm⟩ := recursiveBSAltHelper_mid_isSome_of_success hs
      simp [hm, hvars₀_norm]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases hm : (recursiveBSAltHelper q qs 0 none ((qs.length : ℤ) - 1) 0 0).mid with
      | none =>
        have hlen0 : qs.length = 0 := by
          by_contra hne
          have hpos' : 0 ≤ (qs.length : ℤ) - 1 := by omega
          obtain ⟨m, hm'⟩ := recursiveBSAltHelper_mid_isSome_of_le q qs 0 none
            ((qs.length : ℤ) - 1) 0 0 le_rfl hpos' (by omega)
          rw [hm] at hm'; cases hm'
        have hbase : recursiveBSAltHelper q qs 0 none ((qs.length : ℤ) - 1) 0 0 =
            { success := false, low := 0, mid := none,
              high := (qs.length : ℤ) - 1, leftCalls := 0, rightCalls := 0 } := by
          rw [recursiveBSAltHelper_unfold]
          simp [hlen0]
        simp [hbase, vars₀]
      | some m =>
        simp [hvars₀_norm]; omega

/-- Functional correctness of `binarysearchAlt`: it produces the exact same `"result"` and
`.returned` status as `binarysearch` and `recursiveBS2` on sorted lists. -/
theorem binarysearchAlt_correct (vars : Env) (count : ℕ) (q : ℚ) (qs : List ℚ)
    (hkey : lookupEnv "key" vars = some (.num q))
    (hlst : lookupEnv "lst" vars = some (.list (qs.map .num)))
    (hsorted : qs.SortedLE)
    (hnotTimedOut :
      (run (binarysearchAlt (.var "key") (.var "lst")) .ok vars 0 count).status ≠ .timedOut) :
    let r := run (binarysearchAlt (.var "key") (.var "lst")) .ok vars 0 count
    r.status = .returned ∧
      lookupEnv "result" r.vars = some (.num (recursiveBS2 q qs)) ∧
      (q ∈ qs → 0 ≤ recursiveBS2 q qs ∧ (recursiveBS2 q qs).toNat < qs.length ∧
        qs[(recursiveBS2 q qs).toNat]? = some q) ∧
      (q ∉ qs → recursiveBS2 q qs = -1) := by
  have hkf : IsFreshSearchExpr (.var "key") := isFreshSearchExpr_var (by decide) (by decide)
    (by decide) (by decide)
  have hlf : IsFreshSearchExpr (.var "lst") := isFreshSearchExpr_var (by decide) (by decide)
    (by decide) (by decide)
  have hbr := binarysearchAlt_bridge (.var "key") (.var "lst") hkf hlf
    (exeval_var_of_some hkey) (exeval_var_of_some hlst) count
  have hlt := hbr.1.mp hnotTimedOut
  have hrun := hbr.2 hlt
  have hrec := recursiveBSAlt_eq_recursiveBS2 q qs
  have hsearches := recursiveBS2_searches q qs hsorted
  refine ⟨?_, ?_, hsearches.1, hsearches.2⟩
  · rw [hrun]
  · rw [hrun]
    dsimp only
    cases hm : (recursiveBSAltHelper q qs 0 none ((qs.length : ℤ) - 1) 0 0).mid with
    | none =>
      have hs_false :
          (recursiveBSAltHelper q qs 0 none ((qs.length : ℤ) - 1) 0 0).success = false := by
        by_contra hs
        have hs' :
            (recursiveBSAltHelper q qs 0 none ((qs.length : ℤ) - 1) 0 0).success = true := by
          cases h : (recursiveBSAltHelper q qs 0 none ((qs.length : ℤ) - 1) 0 0).success <;>
            simp_all
        obtain ⟨m, hm'⟩ := recursiveBSAltHelper_mid_isSome_of_success hs'
        rw [hm] at hm'; cases hm'
      have hval : recursiveBS2 q qs = -1 := by
        rw [← hrec, recursiveBSAlt]; simp [hs_false]
      simp [hval]
    | some m =>
      have hval : recursiveBS2 q qs =
          if (recursiveBSAltHelper q qs 0 none ((qs.length : ℤ) - 1) 0 0).success then m
          else -1 := by
        rw [← hrec, recursiveBSAlt]; simp [hm]
      simp [hval]

/-- Path-dependence contrast theorem for Section 4.3 (lines 957–965):
for keys `1` and `5` in `[1, 3, 5]` (each taking `1` recursive step) and missed keys `0` and `6`
(each taking `2` recursive steps), `binarysearch` exhibits identical step counts (`51 = 51` and
`65 = 65`), whereas `binarysearchAlt` exhibits strictly different step counts (`51 < 57` and
`53 < 65`) because selecting the upper half incurs an extra test (`26` vs `20` steps). -/
theorem binarysearchAlt_path_dependence :
    let xs : List ℚ := [1, 3, 5]
    let lstLit := Expr.lit (.list (xs.map .num))
    (run (binarysearch (.lit (.num 1)) lstLit) .ok [] 0 10).steps =
        (run (binarysearch (.lit (.num 5)) lstLit) .ok [] 0 10).steps ∧
      (run (binarysearchAlt (.lit (.num 1)) lstLit) .ok [] 0 10).steps = 51 ∧
      (run (binarysearchAlt (.lit (.num 5)) lstLit) .ok [] 0 10).steps = 57 ∧
      (run (binarysearch (.lit (.num 0)) lstLit) .ok [] 0 10).steps =
        (run (binarysearch (.lit (.num 6)) lstLit) .ok [] 0 10).steps ∧
      (run (binarysearchAlt (.lit (.num 0)) lstLit) .ok [] 0 10).steps = 53 ∧
      (run (binarysearchAlt (.lit (.num 6)) lstLit) .ok [] 0 10).steps = 65 := by
  intro xs lstLit
  have hrec1 : recursiveBSHelper (1 : ℚ) xs 0 none ((xs.length : ℤ) - 1) 0 =
      { success := true, low := 0, mid := some 0, high := 0, calls := 1 } := by
    rw [recursiveBSHelper_unfold]
    norm_num [xs, List.length_cons, List.length_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [recursiveBSHelper_unfold]
    norm_num [xs, List.getElem?_cons_zero, List.getElem?_cons_succ]
  have hrec5 : recursiveBSHelper (5 : ℚ) xs 0 none ((xs.length : ℤ) - 1) 0 =
      { success := true, low := 2, mid := some 2, high := 2, calls := 1 } := by
    rw [recursiveBSHelper_unfold]
    norm_num [xs, List.length_cons, List.length_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [recursiveBSHelper_unfold]
    norm_num [xs, List.getElem?_cons_zero, List.getElem?_cons_succ]
  have hrec0 : recursiveBSHelper (0 : ℚ) xs 0 none ((xs.length : ℤ) - 1) 0 =
      { success := false, low := 0, mid := some 0, high := -1, calls := 2 } := by
    iterate 2
      rw [recursiveBSHelper_unfold]
      norm_num [xs, List.length_cons, List.length_nil,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [recursiveBSHelper_unfold]; norm_num
  have hrec6 : recursiveBSHelper (6 : ℚ) xs 0 none ((xs.length : ℤ) - 1) 0 =
      { success := false, low := 3, mid := some 2, high := 2, calls := 2 } := by
    iterate 2
      rw [recursiveBSHelper_unfold]
      norm_num [xs, List.length_cons, List.length_nil,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [recursiveBSHelper_unfold]; norm_num
  have halt1 : recursiveBSAltHelper (1 : ℚ) xs 0 none ((xs.length : ℤ) - 1) 0 0 =
      { success := true, low := 0, mid := some 0, high := 0, leftCalls := 1, rightCalls := 0 } := by
    rw [recursiveBSAltHelper_unfold]
    norm_num [xs, List.length_cons, List.length_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [recursiveBSAltHelper_unfold]
    norm_num [xs, List.getElem?_cons_zero, List.getElem?_cons_succ]
  have halt5 : recursiveBSAltHelper (5 : ℚ) xs 0 none ((xs.length : ℤ) - 1) 0 0 =
      { success := true, low := 2, mid := some 2, high := 2, leftCalls := 0, rightCalls := 1 } := by
    rw [recursiveBSAltHelper_unfold]
    norm_num [xs, List.length_cons, List.length_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [recursiveBSAltHelper_unfold]
    norm_num [xs, List.getElem?_cons_zero, List.getElem?_cons_succ]
  have halt0 : recursiveBSAltHelper (0 : ℚ) xs 0 none ((xs.length : ℤ) - 1) 0 0 =
      { success := false, low := 0, mid := some 0, high := -1,
        leftCalls := 2, rightCalls := 0 } := by
    iterate 2
      rw [recursiveBSAltHelper_unfold]
      norm_num [xs, List.length_cons, List.length_nil,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [recursiveBSAltHelper_unfold]; norm_num
  have halt6 : recursiveBSAltHelper (6 : ℚ) xs 0 none ((xs.length : ℤ) - 1) 0 0 =
      { success := false, low := 3, mid := some 2, high := 2,
        leftCalls := 0, rightCalls := 2 } := by
    iterate 2
      rw [recursiveBSAltHelper_unfold]
      norm_num [xs, List.length_cons, List.length_nil,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [recursiveBSAltHelper_unfold]; norm_num
  have hfl : IsFreshSearchExpr lstLit := isFreshSearchExpr_lit _
  have hel : exeval lstLit true [] = { ok := true, val := .list (xs.map .num), steps := 1 } :=
    exeval_lit (.list (xs.map .num)) []
  have h1 := (binarysearch_bridge (.lit (.num 1)) lstLit (isFreshSearchExpr_lit _) hfl
    (exeval_lit (.num 1) []) hel 10).2 (by rw [hrec1]; decide)
  have h5 := (binarysearch_bridge (.lit (.num 5)) lstLit (isFreshSearchExpr_lit _) hfl
    (exeval_lit (.num 5) []) hel 10).2 (by rw [hrec5]; decide)
  have h0 := (binarysearch_bridge (.lit (.num 0)) lstLit (isFreshSearchExpr_lit _) hfl
    (exeval_lit (.num 0) []) hel 10).2 (by rw [hrec0]; decide)
  have h6 := (binarysearch_bridge (.lit (.num 6)) lstLit (isFreshSearchExpr_lit _) hfl
    (exeval_lit (.num 6) []) hel 10).2 (by rw [hrec6]; decide)
  have ha1 := (binarysearchAlt_bridge (.lit (.num 1)) lstLit (isFreshSearchExpr_lit _) hfl
    (exeval_lit (.num 1) []) hel 10).2 (by rw [halt1]; decide)
  have ha5 := (binarysearchAlt_bridge (.lit (.num 5)) lstLit (isFreshSearchExpr_lit _) hfl
    (exeval_lit (.num 5) []) hel 10).2 (by rw [halt5]; decide)
  have ha0 := (binarysearchAlt_bridge (.lit (.num 0)) lstLit (isFreshSearchExpr_lit _) hfl
    (exeval_lit (.num 0) []) hel 10).2 (by rw [halt0]; decide)
  have ha6 := (binarysearchAlt_bridge (.lit (.num 6)) lstLit (isFreshSearchExpr_lit _) hfl
    (exeval_lit (.num 6) []) hel 10).2 (by rw [halt6]; decide)
  rw [h1, hrec1, h5, hrec5, h0, hrec0, h6, hrec6, ha1, halt1, ha5, halt5, ha0, halt0, ha6, halt6]
  norm_num

private theorem binarysearchAltLoop_steps_le_unconditional_aux :
    ∀ (w : ℕ) (low high : ℤ) (xs : List Value) (vars : Env) (steps count : ℕ),
      w = (high - low + 1).toNat →
      0 ≤ low →
      high < xs.length →
      lookupEnv "lst" vars = some (.list xs) →
      lookupEnv "low" vars = some (.num low) →
      lookupEnv "high" vars = some (.num high) →
      (run (binarysearchAltLoop (.var "key") (.var "lst")) .ok vars steps count).steps ≤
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
        rw [binarysearchAltLoop_def, run_while_of_false hcond (Value.isTruthy_bool false)]
        simp; omega
      · have hle : low ≤ high := by omega
        have hcond : exeval (.le (.var "low") (.var "high")) true vars =
            { ok := true, val := .bool true, steps := 3 } := by
          rw [exeval_le_of_num (exeval_var_of_some hlow) (exeval_var_of_some hhigh)]
          simp [hle]
        rw [binarysearchAltLoop_def, run_while_of_true hcond (Value.isTruthy_bool true)]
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
        rw [binarysearchAltLoopBody_def, run_seq_of_ok hassignMid]
        by_cases hvalid :
            (∃ q : ℚ, lookupEnv "key" vars₁ = some (.num q)) ∧
              (∃ v : ℚ, (xs[newmid.toNat]'hmid_idx) = .num v)
        · obtain ⟨⟨q, hkey₁⟩, ⟨v, hv⟩⟩ := hvalid
          have hind₁' : exeval (.ind (.var "mid") (.var "lst")) true vars₁ =
              { ok := true, val := .num v, steps := 3 } := by
            rw [hind₁, hv]
          have hlt_test := exeval_lt_of_num (exeval_var_of_some hkey₁) hind₁'
          have heq_test := exeval_eq_of_num (exeval_var_of_some hkey₁) hind₁'
          by_cases hqlt : q < v
          · have hhigh_sub : exeval (.sub (.var "mid") (.lit (.num 1))) true vars₁ =
                { ok := true, val := .num ((newmid - 1 : ℤ) : ℚ), steps := 3 } := by
              rw [exeval_sub_of_num (exeval_var_of_some hmid₁) (exeval_lit (.num 1) vars₁)]
              push_cast; rfl
            rw [run_ifElse_of_true hlt_test (by simp [hqlt]), run_assignVar_of_ok hhigh_sub,
              ← binarysearchAltLoopBody_def, ← binarysearchAltLoop_def]
            have hw_pos : 0 < (high - low + 1).toNat := by omega
            have hw'_le : (newmid - 1 - low + 1).toNat ≤ (high - low + 1).toNat / 2 := by
              have : newmid = (low + high) / 2 := rfl
              omega
            have ih' := binarysearchAltLoop_steps_le_unconditional_aux
              (newmid - 1 - low + 1).toNat low (newmid - 1) xs
              (storeEnv "high" (.num ((newmid - 1 : ℤ) : ℚ)) vars₁) (steps + 20) c'
              rfl hlo (by omega)
              (by rw [lookupEnv_storeEnv_of_ne (show "lst" ≠ "high" by decide)]; exact hlst₁)
              (by rw [lookupEnv_storeEnv_of_ne (show "low" ≠ "high" by decide)]; exact hlow₁)
              (lookupEnv_storeEnv_self _ _ _)
            have hmono : acl2Log2 (newmid - 1 - low + 1).toNat ≤
                acl2Log2 ((high - low + 1).toNat / 2) := acl2Log2_mono hw'_le
            rw [acl2Log2_of_pos hw_pos]
            dsimp only
            rw [show 1 + 3 + (1 + (1 + steps + 3 + 6) + (1 + 1 + 3)) = steps + 20 by omega]
            exact le_trans ih' (by omega)
          · rw [run_ifElse_of_false hlt_test (by simp [hqlt])]
            by_cases hqv : q = v
            · have hret_ne : Status.returned ≠ .ok := by decide
              rw [run_ifElse_of_true heq_test (by simp [hqv]),
                run_ret_of_ok (exeval_var_of_some hmid₁), run_of_ne_ok _ hret_ne]
              have hw_pos : 0 < (high - low + 1).toNat := by omega
              have hlog_pos : 1 ≤ acl2Log2 (high - low + 1).toNat := acl2Log2_pos hw_pos
              dsimp only; omega
            · have hlow_add : exeval (.add (.var "mid") (.lit (.num 1))) true vars₁ =
                  { ok := true, val := .num ((newmid + 1 : ℤ) : ℚ), steps := 3 } := by
                rw [exeval_add_of_num (exeval_var_of_some hmid₁) (exeval_lit (.num 1) vars₁)]
                push_cast; rfl
              rw [run_ifElse_of_false heq_test (by simp [hqv]), run_assignVar_of_ok hlow_add,
                ← binarysearchAltLoopBody_def, ← binarysearchAltLoop_def]
              have hw_pos : 0 < (high - low + 1).toNat := by omega
              have hw'_le : (high - (newmid + 1) + 1).toNat ≤ (high - low + 1).toNat / 2 := by
                have : newmid = (low + high) / 2 := rfl
                omega
              have ih' := binarysearchAltLoop_steps_le_unconditional_aux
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
        · have hnot_ok : (exeval (.lt (.var "key") (.ind (.var "mid") (.var "lst"))) true
              vars₁).ok = false := by
            refine exeval_lt_of_not_ok ?_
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

/-- Unconditional worst-case step bound for `binarysearchAlt`: despite its path-dependent step
costs (`20` vs `26` per halving step), every execution on a list `xs` takes at most
`13 + 26 * acl2Log2 xs.length` steps. -/
theorem binarysearchAlt_steps_le_unconditional (vars : Env) (count : ℕ) (xs : List Value)
    (hlst : lookupEnv "lst" vars = some (.list xs)) :
    (run (binarysearchAlt (.var "key") (.var "lst")) .ok vars 0 count).steps ≤
      13 + 26 * acl2Log2 xs.length := by
  cases count with
  | zero => simp
  | succ c =>
    have hlf : IsFreshSearchExpr (.var "lst") := isFreshSearchExpr_var (by decide) (by decide)
      (by decide) (by decide)
    rw [binarysearchAlt_def, binarysearch_seqn_init_run (.var "lst")
      (binarysearchAltLoop (.var "key") (.var "lst")) hlf (exeval_var_of_some hlst)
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
    have hloop := binarysearchAltLoop_steps_le_unconditional_aux
      ((xs.length : ℤ) - 1 - 0 + 1).toNat 0 ((xs.length : ℤ) - 1) xs vars₀ 7 c.succ
      rfl le_rfl (by omega) hlst₀ hlow₀ hhigh₀
    simp only [Int.sub_zero, Int.sub_add_cancel, Int.toNat_natCast] at hloop
    dsimp only [vars₀] at hloop
    split_ifs with hok
    · dsimp only; omega
    · exact le_trans hloop (by omega)

/-- Hypothesis-free worst-case step bound for `binarysearchAlt` over arbitrary environments `vars`
and clocks `count`. -/
theorem binarysearchAlt_steps_le_all (vars : Env) (count : ℕ) :
    (run (binarysearchAlt (.var "key") (.var "lst")) .ok vars 0 count).steps ≤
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
      rw [binarysearchAlt_def,
        (binarysearch_seqn_init_run_of_not_list (.var "lst")
          (binarysearchAltLoop (.var "key") (.var "lst")) hlf hnot (Nat.succ_pos c)).2]
      exact Nat.zero_le _
  | some v =>
    cases v with
    | list xs =>
      simpa using binarysearchAlt_steps_le_unconditional vars count xs h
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
        rw [binarysearchAlt_def,
          (binarysearch_seqn_init_run_of_not_list (.var "lst")
            (binarysearchAltLoop (.var "key") (.var "lst")) hlf hnot (Nat.succ_pos c)).2]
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
        rw [binarysearchAlt_def,
          (binarysearch_seqn_init_run_of_not_list (.var "lst")
            (binarysearchAltLoop (.var "key") (.var "lst")) hlf hnot (Nat.succ_pos c)).2]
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
        rw [binarysearchAlt_def,
          (binarysearch_seqn_init_run_of_not_list (.var "lst")
            (binarysearchAltLoop (.var "key") (.var "lst")) hlf hnot (Nat.succ_pos c)).2]
        exact Nat.zero_le _

/-- Logarithmic complexity theorem `FunctionLogarithmic2` for the alternative branch-ordered
program `binarysearchAlt` (Section 4.3), with explicit witnesses `c = 51` and `n₀ = 26`. -/
theorem binarysearchAlt_logarithmic_lemma (vars : Env) (count : ℕ) (qs : List ℚ)
    (hlst : lookupEnv "lst" vars = some (.list (qs.map .num))) :
    FunctionLogarithmic2 (binarysearchAlt (.var "key") (.var "lst"))
      (.list (qs.map .num)) vars count := by
  refine (functionLogarithmic2_iff _ _ _ _).mpr
    ⟨51, 26, by decide, by decide, (functionLogarithmic1_iff _ _ _ _ _ _).mpr fun n hn hn26 ↦ ?_⟩
  have hn_eq : n = qs.length := by simpa using hn
  subst hn_eq
  have hsteps := binarysearchAlt_steps_le_unconditional vars count (qs.map .num) hlst
  simp only [List.length_map] at hsteps
  have hlog : 1 ≤ acl2Log2 qs.length := acl2Log2_pos (by omega)
  omega

/-- Non-vacuity witness for `binarysearchAlt_logarithmic_lemma` on a concrete sorted list of
length `32 ≥ 26`. -/
theorem binarysearchAlt_logarithmic_nonvacuity :
    let qs : List ℚ := (List.range 32).map (fun k : ℕ ↦ (k : ℚ))
    let vars : Env := [("key", .num 13), ("lst", .list (qs.map .num))]
    26 ≤ qs.length ∧
      lookupEnv "key" vars = some (.num 13) ∧
      lookupEnv "lst" vars = some (.list (qs.map .num)) ∧
      qs.SortedLE ∧
      (run (binarysearchAlt (.var "key") (.var "lst")) .ok vars 0 10).status ≠ .timedOut ∧
      FunctionLogarithmic2 (binarysearchAlt (.var "key") (.var "lst"))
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
  have hnt : (run (binarysearchAlt (.var "key") (.var "lst")) .ok vars 0 10).status ≠
      .timedOut := by
    rw [(binarysearchAlt_bridge (.var "key") (.var "lst") hkf hlf
      (exeval_var_of_some hkey) (exeval_var_of_some hlst) 10).1]
    have hEq := congrArg BSState.calls
      (recursiveBSAltHelper_eq_bsState (13 : ℚ) qs 0 none ((qs.length : ℤ) - 1) 0 0)
    simp only [Nat.add_zero] at hEq
    have hcalls := recursiveBSHelper_calls_le (13 : ℚ) qs 0 none ((qs.length : ℤ) - 1)
    simp only [Int.sub_zero, Int.sub_add_cancel, Int.toNat_natCast] at hcalls
    have hlog32 : acl2Log2 qs.length = 6 := by
      rw [hlen, acl2Log2_eq_size]
      decide
    omega
  exact ⟨by omega, hkey, hlst, hsorted, hnt,
    binarysearchAlt_logarithmic_lemma vars 10 qs hlst⟩

/-- Worst-case step bound `13 + 26 * acl2Log2 n` for `binarysearchAlt` on lists of length `n`. -/
def worstCaseBinarySearchAltSteps (n : ℕ) : ℕ :=
  13 + 26 * acl2Log2 n

/-- Asymptotic complexity theorem in Mathlib's `Asymptotics.IsBigO` (`=O[atTop]`):
even the path-dependent variant `binarysearchAlt` is `O(log₂ n)`. -/
theorem worstCaseBinarySearchAltSteps_isBigO :
    (fun n : ℕ ↦ (worstCaseBinarySearchAltSteps n : ℝ)) =O[atTop] fun n ↦ Real.logb 2 n := by
  have h1 : (fun n : ℕ ↦ (worstCaseBinarySearchAltSteps n : ℝ)) =O[atTop]
      fun n ↦ (acl2Log2 n : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 39 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog : 1 ≤ acl2Log2 n := acl2Log2_pos hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hnat : worstCaseBinarySearchAltSteps n ≤ 39 * acl2Log2 n := by
      simp only [worstCaseBinarySearchAltSteps]; omega
    exact_mod_cast hnat
  exact h1.trans acl2Log2_isBigO_logb

/-- Asymptotic cost bound in `CslibFrontier`'s canonical `Cslib.CostIsBigO` carrier for
`binarysearchAlt` over arbitrary environments and clocks `(vars, count) : Env × ℕ`. -/
theorem binarysearchAlt_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ Real.logb 2 n)
      (fun p : Env × ℕ ↦ (lookupEnv "lst" p.1).elim 0 Value.len)
      (fun p ↦ (run (binarysearchAlt (.var "key") (.var "lst")) .ok p.1 0 p.2).steps) :=
  costIsBigO_logb_of_le_add_mul_acl2Log2 13 26 fun p ↦ binarysearchAlt_steps_le_all p.1 p.2

end Papers.arxiv_2205_11700
