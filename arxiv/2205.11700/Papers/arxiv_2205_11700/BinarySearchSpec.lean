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

public import Mathlib.Data.List.Sort
public import Papers.arxiv_2205_11700.Asymptotics
import Mathlib.Data.Rat.Floor

/-!
# Recursive Binary Search Specifications and Shared Execution Primitives

This module defines the syntactic binary search loop bodies, the recursive specifications
(`recursiveBSHelper`, `recursiveBS`, `recursiveBS2Helper`, `recursiveBS2`), functional correctness
(`recursiveBS2_searches`), logarithmic call-count bounds, and shared mid-index evaluation helpers
for William D. Young, *Modeling Asymptotic Complexity Using ACL2* (`arXiv:2205.11700`), Sections 3.3
and 4.1.

## Main definitions

- **Imperative search structure**:
  `Papers.arxiv_2205_11700.IsFreshSearchExpr`, `Papers.arxiv_2205_11700.binarysearchSeqnInit`,
  `Papers.arxiv_2205_11700.binarysearchLoopBody`, `Papers.arxiv_2205_11700.binarysearchLoop`,
  `Papers.arxiv_2205_11700.binarysearch`.
- **Recursive specifications**:
  `Papers.arxiv_2205_11700.BSState`, `Papers.arxiv_2205_11700.recursiveBSHelper`,
  `Papers.arxiv_2205_11700.recursiveBS`, `Papers.arxiv_2205_11700.recursiveBS2Helper`,
  `Papers.arxiv_2205_11700.recursiveBS2`.

## Main results

- `Papers.arxiv_2205_11700.recursiveBS_eq_recursiveBS2`: exact equivalence of the two recursive
  specifications.
- `Papers.arxiv_2205_11700.recursiveBS2_searches`: functional correctness on sorted lists.
- `Papers.arxiv_2205_11700.recursiveBSHelper_calls_le`,
  `Papers.arxiv_2205_11700.recursiveBSHelper_succ_calls_le`: logarithmic halving call bounds.
- `Papers.arxiv_2205_11700.binarysearch_seqn_init_run`,
  `Papers.arxiv_2205_11700.binarysearch_mid_assign_and_ind`: shared interpreter execution
  primitives.

## Source correspondence

- `modeling-asymptotic-complexity-in-acl2.tex`,
  Section 3.3 (, lines 555–568): `binarysearchLoopBody`,
  `binarysearchLoop`, `binarysearch`.
- Section 4.1 (, lines 678–776): `BSState`, `recursiveBSHelper`,
  `recursiveBS`, `recursiveBS2Helper`, `recursiveBS2`, `recursiveBS_eq_recursiveBS2`, and
  `recursiveBS2_searches`.
-/

public section

namespace Papers.arxiv_2205_11700

/-- Syntactic freshness predicate ensuring an input expression does not refer to the loop local
variables `"low"`, `"high"`, `"mid"`, or `"result"`. -/
def IsFreshSearchExpr : Expr → Prop
  | .var s => s ≠ "low" ∧ s ≠ "high" ∧ s ≠ "mid" ∧ s ≠ "result"
  | .lit _ => True
  | _ => False

theorem isFreshSearchExpr_var {s : String} (h₁ : s ≠ "low") (h₂ : s ≠ "high")
    (h₃ : s ≠ "mid") (h₄ : s ≠ "result") : IsFreshSearchExpr (.var s) := by
  exact ⟨h₁, h₂, h₃, h₄⟩

@[simp]
theorem isFreshSearchExpr_lit (v : Value) : IsFreshSearchExpr (.lit v) := by
  trivial

/-- Expression freshness preserves `exeval` across assignments to `"low"`, `"high"`, `"mid"`,
and `"result"`. -/
theorem exeval_storeEnv_of_fresh {e : Expr} (he : IsFreshSearchExpr e)
    {k : String} (hk : k = "low" ∨ k = "high" ∨ k = "mid" ∨ k = "result")
    (v : Value) (vars : Env) :
    exeval e true (storeEnv k v vars) = exeval e true vars := by
  cases e with
  | var s =>
    rcases he with ⟨h₁, h₂, h₃, h₄⟩
    have hne : s ≠ k := by rcases hk with rfl | rfl | rfl | rfl <;> assumption
    cases hl : lookupEnv s vars with
    | none =>
      exact (exeval_var_of_none (by simpa [lookupEnv_storeEnv_of_ne hne] using hl)).trans
        (exeval_var_of_none hl).symm
    | some u =>
      exact (exeval_var_of_some (by simpa [lookupEnv_storeEnv_of_ne hne] using hl)).trans
        (exeval_var_of_some hl).symm
  | lit _ => simp
  | _ => simp [IsFreshSearchExpr] at he

private theorem rat_floor_int_add_div_two (a b : ℤ) :
    Rat.floor (((a : ℚ) + (b : ℚ)) / (2 : ℚ)) = (a + b) / 2 := by
  rw [← Int.cast_add, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num]
  exact Rat.floor_intCast_div_natCast (a + b) 2

/-- Loop body of imperative binary search (, lines 559–567). -/
def binarysearchLoopBody (keyExpr lstExpr : Expr) : Stmt :=
  .seq (Stmt.assignVar "mid" (.idiv (.add (.var "low") (.var "high")) (.lit (.num 2))))
    (.ifElse (.eq keyExpr (.ind (.var "mid") lstExpr))
      (.ret (.var "mid"))
      (.ifElse (.lt keyExpr (.ind (.var "mid") lstExpr))
        (Stmt.assignVar "high" (.sub (.var "mid") (.lit (.num 1))))
        (Stmt.assignVar "low" (.add (.var "mid") (.lit (.num 1))))))

/-- `while` loop statement of imperative binary search (, lines 558–567). -/
def binarysearchLoop (keyExpr lstExpr : Expr) : Stmt :=
  .while (.le (.var "low") (.var "high")) (binarysearchLoopBody keyExpr lstExpr)

/-- Wraps a loop statement inside the binary search prologue (`low := 0; high := len lst - 1`)
and epilogue (`return -1`). -/
def binarysearchSeqnInit (lstExpr : Expr) (loopStmt : Stmt) : Stmt :=
  Stmt.seqn
    [ Stmt.assignVar "low" (.lit (.num 0)),
      Stmt.assignVar "high" (.sub (.len lstExpr) (.lit (.num 1))),
      loopStmt,
      .ret (.lit (.num (-1))) ]

/-- Imperative binary search program `(binarysearch key lst)` from Figure 5 (,
lines 555–568). -/
def binarysearch (keyExpr lstExpr : Expr) : Stmt :=
  binarysearchSeqnInit lstExpr (binarysearchLoop keyExpr lstExpr)

/-- Shared initialization-and-epilogue reduction for binary search loop wrappers. -/
theorem binarysearch_seqn_init_run (lstExpr : Expr) (loopStmt : Stmt)
    (hlf : IsFreshSearchExpr lstExpr)
    {vars : Env} {xs : List Value}
    (hlst : exeval lstExpr true vars = { ok := true, val := .list xs, steps := 1 })
    {count : ℕ} (hc : 0 < count) :
    let vars₀ := storeEnv "high" (.num (((xs.length : ℤ) - 1 : ℤ) : ℚ))
      (storeEnv "low" (.num 0) vars)
    run (binarysearchSeqnInit lstExpr loopStmt) .ok vars 0 count =
      (let rLoop := run loopStmt .ok vars₀ 7 count
       if rLoop.status = .ok then
         { status := .returned, vars := storeEnv "result" (.num (-1)) rLoop.vars,
           steps := 2 + rLoop.steps }
       else rLoop) := by
  cases count with
  | zero => omega
  | succ c =>
    let sLow := Stmt.assignVar "low" (.lit (.num 0))
    let sHigh := Stmt.assignVar "high" (.sub (.len lstExpr) (.lit (.num 1)))
    let sRet := Stmt.ret (.lit (.num (-1)))
    have h1 : run sLow .ok vars 0 (c + 1) =
        { status := .ok, vars := storeEnv "low" (.num 0) vars, steps := 2 } :=
      run_assignVar_of_ok (exeval_lit (.num 0) vars) 0 c
    have hlst_low : exeval lstExpr true (storeEnv "low" (.num 0) vars) =
        { ok := true, val := .list xs, steps := 1 } := by
      rw [exeval_storeEnv_of_fresh hlf (Or.inl rfl) _ vars, hlst]
    have hhigh_eval : exeval (.sub (.len lstExpr) (.lit (.num 1))) true
        (storeEnv "low" (.num 0) vars) =
        { ok := true, val := .num (((xs.length : ℤ) - 1 : ℤ) : ℚ), steps := 4 } := by
      rw [exeval_sub_of_num (exeval_len_of_list hlst_low) (exeval_lit (.num 1) _)]
      simp
    have h2 : run sHigh .ok (storeEnv "low" (.num 0) vars) 2 (c + 1) =
        { status := .ok,
          vars := storeEnv "high" (.num (((xs.length : ℤ) - 1 : ℤ) : ℚ))
            (storeEnv "low" (.num 0) vars),
          steps := 7 } := by
      rw [run_assignVar_of_ok hhigh_eval]
    simp only [binarysearchSeqnInit, Stmt.seqn_cons_cons, Stmt.seqn_singleton]
    rw [run_seq_of_ok h1, run_seq_of_ok h2, run_seq_succ]
    dsimp only
    split_ifs with hok
    · rw [hok, run_ret_of_ok (exeval_lit (.num (-1)) _)]
    · rw [run_of_ne_ok sRet hok]

/-- Executing `binarysearchSeqnInit` when `lstExpr` fails to evaluate to a list yields a
runtime `.error` with `0` steps. -/
theorem binarysearch_seqn_init_run_of_not_list (lstExpr : Expr) (loopStmt : Stmt)
    (hlf : IsFreshSearchExpr lstExpr) {vars : Env}
    (hnot : ¬ ∃ xs : List Value,
      (exeval lstExpr true vars).ok = true ∧ (exeval lstExpr true vars).val = .list xs)
    {count : ℕ} (hc : 0 < count) :
    (run (binarysearchSeqnInit lstExpr loopStmt) .ok vars 0 count).status = .error ∧
      (run (binarysearchSeqnInit lstExpr loopStmt) .ok vars 0 count).steps = 0 := by
  cases count with
  | zero => omega
  | succ c =>
    let sLow := Stmt.assignVar "low" (.lit (.num 0))
    let sHigh := Stmt.assignVar "high" (.sub (.len lstExpr) (.lit (.num 1)))
    have h1 : run sLow .ok vars 0 (c + 1) =
        { status := .ok, vars := storeEnv "low" (.num 0) vars, steps := 2 } :=
      run_assignVar_of_ok (exeval_lit (.num 0) vars) 0 c
    have hnot' : ¬ ∃ xs : List Value,
        (exeval lstExpr true (storeEnv "low" (.num 0) vars)).ok = true ∧
          (exeval lstExpr true (storeEnv "low" (.num 0) vars)).val = .list xs := by
      rwa [exeval_storeEnv_of_fresh hlf (Or.inl rfl) _ vars]
    have hfail : (exeval (.sub (.len lstExpr) (.lit (.num 1))) true
        (storeEnv "low" (.num 0) vars)).ok = false :=
      exeval_sub_of_not_ok_left (exeval_len_of_not_list hnot')
    have h2 : run sHigh .ok (storeEnv "low" (.num 0) vars) 2 (c + 1) =
        runError (storeEnv "low" (.num 0) vars) :=
      run_assignVar_of_not_ok hfail 2 c
    simp only [binarysearchSeqnInit, Stmt.seqn_cons_cons, Stmt.seqn_singleton]
    rw [run_seq_of_ok h1, run_seq_succ, h2]
    simp only [runError_status, runError_vars, runError_steps]
    rw [run_of_ne_ok _ (show Status.error ≠ .ok by decide)]
    exact ⟨rfl, rfl⟩

/-- Shared midpoint assignment and list-indexing step inside binary search loop bodies. -/
theorem binarysearch_mid_assign_and_ind (lstExpr : Expr) (hlf : IsFreshSearchExpr lstExpr)
    {vars : Env} {xs : List Value} {low high : ℤ}
    (hlst : exeval lstExpr true vars = { ok := true, val := .list xs, steps := 1 })
    (hlow : lookupEnv "low" vars = some (.num low))
    (hhigh : lookupEnv "high" vars = some (.num high))
    (hlo : 0 ≤ low) (hle : low ≤ high) (hhi : high < xs.length)
    (steps count : ℕ) :
    let newmid := (low + high) / 2
    let vars₁ := storeEnv "mid" (.num newmid) vars
    have hidx : newmid.toNat < xs.length := by omega
    run (Stmt.assignVar "mid" (.idiv (.add (.var "low") (.var "high")) (.lit (.num 2))))
        .ok vars steps (count + 1) =
        { status := .ok, vars := vars₁, steps := steps + 6 } ∧
      exeval (.ind (.var "mid") lstExpr) true vars₁ =
        { ok := true, val := xs[newmid.toNat]'hidx, steps := 3 } ∧
      lookupEnv "mid" vars₁ = some (.num newmid) ∧
      lookupEnv "low" vars₁ = some (.num low) ∧
      lookupEnv "high" vars₁ = some (.num high) := by
  intro newmid vars₁ hidx
  have hidiv : exeval (.idiv (.add (.var "low") (.var "high")) (.lit (.num 2))) true vars =
      { ok := true, val := .num (newmid : ℚ), steps := 5 } := by
    rw [exeval_idiv_of_num (q₁ := (low : ℚ) + (high : ℚ)) (q₂ := 2) (by norm_num)
      (exeval_add_of_num (exeval_var_of_some hlow) (exeval_var_of_some hhigh))
      (exeval_lit (.num 2) vars)]
    simp [newmid, rat_floor_int_add_div_two]
  have hassignMid : run (Stmt.assignVar "mid" (.idiv (.add (.var "low") (.var "high"))
      (.lit (.num 2)))) .ok vars steps (count + 1) =
      { status := .ok, vars := vars₁, steps := steps + 6 } := by
    rw [run_assignVar_of_ok hidiv]
    dsimp only [vars₁]
    congr 1
    omega
  have hlst₁ : exeval lstExpr true vars₁ = { ok := true, val := .list xs, steps := 1 } := by
    rw [exeval_storeEnv_of_fresh hlf (Or.inr (Or.inr (Or.inl rfl))) _ vars, hlst]
  have hmid₁ : lookupEnv "mid" vars₁ = some (.num newmid) := lookupEnv_storeEnv_self _ _ _
  have hmid_eq : (newmid : ℚ) = ((newmid.toNat : ℕ) : ℚ) := by
    have : (newmid : ℤ) = (newmid.toNat : ℤ) := by omega
    exact_mod_cast this
  have hind₁ : exeval (.ind (.var "mid") lstExpr) true vars₁ =
      { ok := true, val := xs[newmid.toNat]'hidx, steps := 3 } := by
    have hvm : exeval (.var "mid") true vars₁ =
        { ok := true, val := .num (newmid.toNat : ℚ), steps := 1 } := by
      rw [exeval_var_of_some hmid₁, hmid_eq]
    exact exeval_ind_of_nat_list hidx hvm hlst₁
  refine ⟨hassignMid, hind₁, hmid₁, ?_, ?_⟩
  · simpa [vars₁, lookupEnv_storeEnv_of_ne (show "low" ≠ "mid" by decide)] using hlow
  · simpa [vars₁, lookupEnv_storeEnv_of_ne (show "high" ≠ "mid" by decide)] using hhigh

/-- Executing `binarysearch` reduces via `binarysearch_seqn_init_run` to `binarysearchLoop`. -/
theorem run_binarysearch_eq (keyExpr lstExpr : Expr)
    (hlf : IsFreshSearchExpr lstExpr) {vars : Env} {xs : List Value}
    (hlst : exeval lstExpr true vars = { ok := true, val := .list xs, steps := 1 })
    {count : ℕ} (hc : 0 < count) :
    let vars₀ := storeEnv "high" (.num (((xs.length : ℤ) - 1 : ℤ) : ℚ))
      (storeEnv "low" (.num 0) vars)
    run (binarysearch keyExpr lstExpr) .ok vars 0 count =
      (let rLoop := run (binarysearchLoop keyExpr lstExpr) .ok vars₀ 7 count
       if rLoop.status = .ok then
         { status := .returned, vars := storeEnv "result" (.num (-1)) rLoop.vars,
           steps := 2 + rLoop.steps }
       else rLoop) := by
  exact binarysearch_seqn_init_run lstExpr (binarysearchLoop keyExpr lstExpr) hlf hlst hc

/-- Executing `binarysearch` when `lstExpr` fails to evaluate to a list yields `.error` in
`0` steps. -/
theorem run_binarysearch_of_not_list (keyExpr lstExpr : Expr)
    (hlf : IsFreshSearchExpr lstExpr) {vars : Env}
    (hnot : ¬ ∃ xs : List Value,
      (exeval lstExpr true vars).ok = true ∧ (exeval lstExpr true vars).val = .list xs)
    {count : ℕ} (hc : 0 < count) :
    (run (binarysearch keyExpr lstExpr) .ok vars 0 count).status = .error ∧
      (run (binarysearch keyExpr lstExpr) .ok vars 0 count).steps = 0 := by
  exact binarysearch_seqn_init_run_of_not_list lstExpr
    (binarysearchLoop keyExpr lstExpr) hlf hnot hc

/-- One iteration of `binarysearchLoop` when the loop guard `low ≤ high` evaluates to `true`. -/
theorem run_binarysearchLoop_of_true (keyExpr lstExpr : Expr) {vars : Env} {v : Value} {k : ℕ}
    (h : exeval (.le (.var "low") (.var "high")) true vars = { ok := true, val := v, steps := k })
    (hv : v.isTruthy = true) (steps count : ℕ) :
    run (binarysearchLoop keyExpr lstExpr) .ok vars steps (count + 1) =
      let bodyRes := run (binarysearchLoopBody keyExpr lstExpr) .ok vars (1 + steps + k)
        (count + 1)
      run (binarysearchLoop keyExpr lstExpr) bodyRes.status bodyRes.vars bodyRes.steps count := by
  exact run_while_of_true h hv steps count

/-- Exiting `binarysearchLoop` when the loop guard `low ≤ high` evaluates to `false`. -/
theorem run_binarysearchLoop_of_false (keyExpr lstExpr : Expr) {vars : Env} {v : Value} {k : ℕ}
    (h : exeval (.le (.var "low") (.var "high")) true vars = { ok := true, val := v, steps := k })
    (hv : v.isTruthy = false) (steps count : ℕ) :
    run (binarysearchLoop keyExpr lstExpr) .ok vars steps (count + 1) =
      { status := .ok, vars := vars, steps := 1 + k + steps } := by
  exact run_while_of_false h hv steps count

/-- Execution reduction for `binarysearchLoopBody` after computing `mid`. -/
theorem run_binarysearchLoopBody_eq (keyExpr lstExpr : Expr) {vars vars₁ : Env}
    {steps steps₁ count : ℕ}
    (hmid : run (Stmt.assignVar "mid" (.idiv (.add (.var "low") (.var "high")) (.lit (.num 2))))
      .ok vars steps (count + 1) = { status := .ok, vars := vars₁, steps := steps₁ }) :
    run (binarysearchLoopBody keyExpr lstExpr) .ok vars steps (count + 1) =
      run (.ifElse (.eq keyExpr (.ind (.var "mid") lstExpr)) (.ret (.var "mid"))
        (.ifElse (.lt keyExpr (.ind (.var "mid") lstExpr))
          (Stmt.assignVar "high" (.sub (.var "mid") (.lit (.num 1))))
          (Stmt.assignVar "low" (.add (.var "mid") (.lit (.num 1))))))
        .ok vars₁ steps₁ (count + 1) := by
  exact run_seq_of_ok hmid

/-- Normalizes local search environment updates after updating `"mid"` and `"high"`. -/
theorem normalizeSearchVars_of_high {vars : Env}
    (hlo : (lookupEnv "low" vars).isSome) (hhi : (lookupEnv "high" vars).isSome)
    (h'' m'' l' m' h' : Value) :
    storeEnv "mid" m' (storeEnv "high" h' (storeEnv "low" l'
      (storeEnv "high" h'' (storeEnv "mid" m'' vars)))) =
      storeEnv "mid" m' (storeEnv "high" h' (storeEnv "low" l' vars)) := by
  have h1 : storeEnv "low" l' (storeEnv "high" h'' (storeEnv "mid" m'' vars)) =
      storeEnv "high" h'' (storeEnv "mid" m'' (storeEnv "low" l' vars)) := by
    rw [storeEnv_comm_of_isSome_right (show "high" ≠ "low" by decide)]
    · rw [storeEnv_comm_of_isSome_right (show "mid" ≠ "low" by decide) hlo]
    · simpa [lookupEnv_storeEnv_of_ne (show "low" ≠ "mid" by decide)] using hlo
  rw [h1, storeEnv_storeEnv_self]
  have hhi_low : (lookupEnv "high" (storeEnv "low" l' vars)).isSome := by
    simpa [lookupEnv_storeEnv_of_ne (show "high" ≠ "low" by decide)] using hhi
  rw [storeEnv_comm_of_isSome_right (show "mid" ≠ "high" by decide) hhi_low]
  simp

/-- Normalizes local search environment updates after updating `"mid"` and `"low"`. -/
theorem normalizeSearchVars_of_low {vars : Env}
    (hlo : (lookupEnv "low" vars).isSome) (hhi : (lookupEnv "high" vars).isSome)
    (l'' m'' l' m' h' : Value) :
    storeEnv "mid" m' (storeEnv "high" h' (storeEnv "low" l'
      (storeEnv "low" l'' (storeEnv "mid" m'' vars)))) =
      storeEnv "mid" m' (storeEnv "high" h' (storeEnv "low" l' vars)) := by
  rw [storeEnv_storeEnv_self]
  rw [storeEnv_comm_of_isSome_right (show "mid" ≠ "low" by decide) hlo]
  have hhi_low : (lookupEnv "high" (storeEnv "low" l' vars)).isSome := by
    simpa [lookupEnv_storeEnv_of_ne (show "high" ≠ "low" by decide)] using hhi
  rw [storeEnv_comm_of_isSome_right (show "mid" ≠ "high" by decide) hhi_low]
  simp

/-- Five-tuple `(success, low, mid, high, calls)` returned by `recursiveBSHelper`
(, lines 678–695). -/
@[ext]
structure BSState where
  /-- Whether `key` was found at index `mid`. -/
  success : Bool
  /-- Final lower bound. -/
  low : ℤ
  /-- Midpoint evaluated on the last iteration, or `none` if the loop never entered. -/
  mid : Option ℤ
  /-- Final upper bound. -/
  high : ℤ
  /-- Number of non-returning halving iterations performed. -/
  calls : ℕ
  deriving DecidableEq

/-- Recursive binary search helper `(recursiveBS-helper key lst low mid high calls)` from
Figure 6 (, lines 678–695). -/
def recursiveBSHelper
    (key : ℚ) (lst : List ℚ) (low : ℤ) (mid : Option ℤ) (high : ℤ) (calls : ℕ) : BSState :=
  if high < low ∨ low < 0 then
    { success := false, low := low, mid := mid, high := high, calls := calls }
  else
    let newmid := (low + high) / 2
    match lst[newmid.toNat]? with
    | none => { success := false, low := low, mid := mid, high := high, calls := calls }
    | some v =>
      if key = v then
        { success := true, low := low, mid := some newmid, high := high, calls := calls }
      else if key < v then
        recursiveBSHelper key lst low (some newmid) (newmid - 1) (calls + 1)
      else
        recursiveBSHelper key lst (newmid + 1) (some newmid) high (calls + 1)
termination_by (high - low + 1).toNat

/-- Recursive binary search `(recursiveBS key lst)` from Figure 6 (,
lines 697–702). -/
def recursiveBS (key : ℚ) (lst : List ℚ) : ℤ :=
  let res := recursiveBSHelper key lst 0 none ((lst.length : ℤ) - 1) 0
  if res.success then res.mid.getD (-1) else -1

/-- Equation unfolding lemma for `recursiveBSHelper`. -/
theorem recursiveBSHelper_unfold
    (key : ℚ) (lst : List ℚ) (low : ℤ) (mid : Option ℤ) (high : ℤ) (calls : ℕ) :
    recursiveBSHelper key lst low mid high calls =
      if high < low ∨ low < 0 then
        { success := false, low := low, mid := mid, high := high, calls := calls }
      else
        let newmid := (low + high) / 2
        match lst[newmid.toNat]? with
        | none => { success := false, low := low, mid := mid, high := high, calls := calls }
        | some v =>
          if key = v then
            { success := true, low := low, mid := some newmid, high := high, calls := calls }
          else if key < v then
            recursiveBSHelper key lst low (some newmid) (newmid - 1) (calls + 1)
          else
            recursiveBSHelper key lst (newmid + 1) (some newmid) high (calls + 1) := by
  exact recursiveBSHelper.eq_def _ _ _ _ _ _

/-- When `recursiveBSHelper` succeeds at midpoint `m`, `recursiveBS` returns `m`. -/
theorem recursiveBS_eq_of_success {key : ℚ} {lst : List ℚ} {m : ℤ}
    (hs : (recursiveBSHelper key lst 0 none ((lst.length : ℤ) - 1) 0).success = true)
    (hm : (recursiveBSHelper key lst 0 none ((lst.length : ℤ) - 1) 0).mid = some m) :
    recursiveBS key lst = m := by
  simp [recursiveBS, hs, hm]

/-- When `recursiveBSHelper` terminates with `success = false`, `recursiveBS` returns `-1`. -/
theorem recursiveBS_eq_of_not_success {key : ℚ} {lst : List ℚ}
    (hs : (recursiveBSHelper key lst 0 none ((lst.length : ℤ) - 1) 0).success = false) :
    recursiveBS key lst = -1 := by
  simp [recursiveBS, hs]

/-- Simplified recursive binary search helper `(recursiveBS2-helper key lst low high)`
(Section 4.1, lines 744–755). -/
def recursiveBS2Helper (key : ℚ) (lst : List ℚ) (low high : ℤ) : ℤ :=
  if high < low ∨ low < 0 then
    -1
  else
    let newmid := (low + high) / 2
    match lst[newmid.toNat]? with
    | none => -1
    | some v =>
      if key = v then
        newmid
      else if key < v then
        recursiveBS2Helper key lst low (newmid - 1)
      else
        recursiveBS2Helper key lst (newmid + 1) high
termination_by (high - low + 1).toNat

/-- Simplified recursive binary search `(recursiveBS2 key lst)` (Section 4.1, lines 757–758). -/
def recursiveBS2 (key : ℚ) (lst : List ℚ) : ℤ :=
  recursiveBS2Helper key lst 0 ((lst.length : ℤ) - 1)

/-- Shift-invariance of `recursiveBSHelper` with respect to the initial `calls` counter. -/
theorem recursiveBSHelper_calls_shift (key : ℚ) (lst : List ℚ)
    (low : ℤ) (mid : Option ℤ) (high : ℤ) (calls : ℕ) :
    recursiveBSHelper key lst low mid high calls =
      { (recursiveBSHelper key lst low mid high 0) with
        calls := calls + (recursiveBSHelper key lst low mid high 0).calls } := by
  induction hweq : (high - low + 1).toNat using Nat.strong_induction_on
      generalizing low mid high calls with
  | ind w ih =>
    rw [recursiveBSHelper.eq_def, recursiveBSHelper.eq_def]
    by_cases hnot : high < low ∨ low < 0
    · simp [hnot]
    · simp only [hnot, ↓reduceIte]
      set newmid := (low + high) / 2
      cases hget : lst[newmid.toNat]? with
      | none => simp
      | some v =>
        dsimp only
        by_cases hkv : key = v
        · simp [hkv]
        · by_cases hlt : key < v
          · simp only [hkv, hlt, ↓reduceIte]
            have hdec : (newmid - 1 - low + 1).toNat < w := by omega
            have ih₁ := ih _ hdec low (some newmid) (newmid - 1) (calls + 1) rfl
            have ih₀ := ih _ hdec low (some newmid) (newmid - 1) 1 rfl
            rw [ih₁, ih₀]
            ext <;> simp
            omega
          · simp only [hkv, hlt, ↓reduceIte]
            have hdec : (high - (newmid + 1) + 1).toNat < w := by omega
            have ih₁ := ih _ hdec (newmid + 1) (some newmid) high (calls + 1) rfl
            have ih₀ := ih _ hdec (newmid + 1) (some newmid) high 1 rfl
            rw [ih₁, ih₀]
            ext <;> simp
            omega

/-- `recursiveBSHelper` always produces a `some` midpoint when `low ≤ high` and
`high < lst.length`. -/
theorem recursiveBSHelper_mid_isSome_of_le (key : ℚ) (lst : List ℚ)
    (low : ℤ) (mid : Option ℤ) (high : ℤ) (calls : ℕ)
    (hlo : 0 ≤ low) (hle : low ≤ high) (hhi : high < lst.length) :
    ∃ m : ℤ, (recursiveBSHelper key lst low mid high calls).mid = some m := by
  induction hweq : (high - low + 1).toNat using Nat.strong_induction_on
      generalizing low mid high calls with
  | ind w ih =>
    rw [recursiveBSHelper.eq_def]
    simp only [show ¬(high < low ∨ low < 0) by omega, ↓reduceIte]
    set newmid := (low + high) / 2
    have hnm_lt : newmid.toNat < lst.length := by omega
    rw [List.getElem?_eq_getElem hnm_lt]
    dsimp only
    by_cases heq : key = lst[newmid.toNat]'hnm_lt
    · simp only [heq, ↓reduceIte]; exact ⟨newmid, rfl⟩
    · by_cases hlt : key < lst[newmid.toNat]'hnm_lt
      · simp only [heq, hlt, ↓reduceIte]
        by_cases hle' : low ≤ newmid - 1
        · have hdec : (newmid - 1 - low + 1).toNat < w := by omega
          exact ih _ hdec low (some newmid) (newmid - 1) (calls + 1) hlo hle' (by omega) rfl
        · rw [recursiveBSHelper.eq_def]
          simp only [show newmid - 1 < low ∨ low < 0 by omega, ↓reduceIte]
          exact ⟨newmid, rfl⟩
      · simp only [heq, hlt, ↓reduceIte]
        by_cases hle' : newmid + 1 ≤ high
        · have hdec : (high - (newmid + 1) + 1).toNat < w := by omega
          exact ih _ hdec (newmid + 1) (some newmid) high (calls + 1) (by omega) hle' hhi rfl
        · rw [recursiveBSHelper.eq_def]
          simp only [show high < newmid + 1 ∨ newmid + 1 < 0 by omega, ↓reduceIte]
          exact ⟨newmid, rfl⟩

/-- `recursiveBSHelper` always produces a `some` midpoint when `success = true`. -/
theorem recursiveBSHelper_mid_isSome_of_success {key : ℚ} {lst : List ℚ}
    {low : ℤ} {mid : Option ℤ} {high : ℤ} {calls : ℕ}
    (hs : (recursiveBSHelper key lst low mid high calls).success = true) :
    ∃ m : ℤ, (recursiveBSHelper key lst low mid high calls).mid = some m := by
  induction hweq : (high - low + 1).toNat using Nat.strong_induction_on
      generalizing low mid high calls with
  | ind w ih =>
    rw [recursiveBSHelper.eq_def] at hs ⊢
    by_cases hnot : high < low ∨ low < 0
    · simp [hnot] at hs
    · simp only [hnot, ↓reduceIte] at hs ⊢
      set newmid := (low + high) / 2
      cases hget : lst[newmid.toNat]? with
      | none => simp [hget] at hs
      | some v =>
        simp only [hget] at hs ⊢
        by_cases heq : key = v
        · simp only [heq, ↓reduceIte]; exact ⟨newmid, rfl⟩
        · by_cases hlt : key < v
          · simp only [heq, hlt, ↓reduceIte] at hs ⊢
            have hdec : (newmid - 1 - low + 1).toNat < w := by omega
            exact ih _ hdec hs rfl
          · simp only [heq, hlt, ↓reduceIte] at hs ⊢
            have hdec : (high - (newmid + 1) + 1).toNat < w := by omega
            exact ih _ hdec hs rfl

/-- Equivalence between `recursiveBSHelper` and `recursiveBS2Helper` (Section 4.1,
lines 733–737). -/
theorem recursiveBSHelper_eq_recursiveBS2Helper
    (key : ℚ) (lst : List ℚ) (low : ℤ) (mid : Option ℤ) (high : ℤ) (calls : ℕ) :
    (let res := recursiveBSHelper key lst low mid high calls
     if res.success then res.mid.getD (-1) else -1) =
      recursiveBS2Helper key lst low high := by
  induction hweq : (high - low + 1).toNat using Nat.strong_induction_on
      generalizing low mid high calls with
  | ind w ih =>
    rw [recursiveBSHelper.eq_def, recursiveBS2Helper.eq_def]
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
            exact ih _ hdec low (some newmid) (newmid - 1) (calls + 1) rfl
          · simp only [heq, hlt, ↓reduceIte]
            have hdec : (high - (newmid + 1) + 1).toNat < w := by omega
            exact ih _ hdec (newmid + 1) (some newmid) high (calls + 1) rfl

/-- Exact equivalence between `recursiveBS` and `recursiveBS2` (Section 4.1, lines 733–737). -/
theorem recursiveBS_eq_recursiveBS2 (key : ℚ) (lst : List ℚ) :
    recursiveBS key lst = recursiveBS2 key lst := by
  exact recursiveBSHelper_eq_recursiveBS2Helper key lst 0 none ((lst.length : ℤ) - 1) 0

private theorem recursiveBS2Helper_mem_of_sortedLE {key : ℚ} {lst : List ℚ}
    (hsorted : lst.SortedLE) {low high : ℤ} (hlo : 0 ≤ low) (hhi : high < lst.length)
    {idx : ℕ} (hidx_lo : low ≤ idx) (hidx_hi : (idx : ℤ) ≤ high) (hidx_lt : idx < lst.length)
    (hidx_eq : lst[idx]'hidx_lt = key) :
    let r := recursiveBS2Helper key lst low high
    0 ≤ r ∧ r.toNat < lst.length ∧ lst[r.toNat]? = some key := by
  induction hweq : (high - low + 1).toNat using Nat.strong_induction_on
      generalizing low high with
  | ind w ih =>
    rw [recursiveBS2Helper.eq_def]
    simp only [show ¬(high < low ∨ low < 0) by omega, ↓reduceIte]
    set newmid := (low + high) / 2
    have hnm_nonneg : 0 ≤ newmid := by omega
    have hnm_lt : newmid.toNat < lst.length := by omega
    rw [List.getElem?_eq_getElem hnm_lt]
    dsimp only
    by_cases heq : key = lst[newmid.toNat]'hnm_lt
    · simp only [heq, ↓reduceIte]
      refine ⟨hnm_nonneg, hnm_lt, ?_⟩
      rw [List.getElem?_eq_getElem hnm_lt]
    · by_cases hlt : key < lst[newmid.toNat]'hnm_lt
      · simp only [heq, hlt, ↓reduceIte]
        have hidx_lt_nm : idx < newmid.toNat := by
          by_contra hge
          have hnm_le_idx : newmid.toNat ≤ idx := Nat.le_of_not_lt hge
          have hval : lst[newmid.toNat]'hnm_lt ≤ lst[idx]'hidx_lt :=
            hsorted.getElem_le_getElem_of_le hnm_le_idx
          rw [hidx_eq] at hval
          linarith
        have hdec : (newmid - 1 - low + 1).toNat < w := by omega
        exact ih _ hdec (low := low) (high := newmid - 1) hlo (by omega) hidx_lo (by omega) rfl
      · simp only [heq, hlt, ↓reduceIte]
        have hnm_lt_idx : newmid.toNat < idx := by
          by_contra hle
          have hidx_le_nm : idx ≤ newmid.toNat := Nat.le_of_not_lt hle
          have hval : lst[idx]'hidx_lt ≤ lst[newmid.toNat]'hnm_lt :=
            hsorted.getElem_le_getElem_of_le hidx_le_nm
          rw [hidx_eq] at hval
          rcases lt_or_eq_of_le hval with hgt | heq'
          · exact hlt hgt
          · exact heq heq'
        have hdec : (high - (newmid + 1) + 1).toNat < w := by omega
        exact ih _ hdec (low := newmid + 1) (high := high) (by omega) hhi (by omega) hidx_hi rfl

private theorem recursiveBS2Helper_eq_neg_one_of_notMem {key : ℚ} {lst : List ℚ}
    (hnotMem : key ∉ lst) (low high : ℤ) :
    recursiveBS2Helper key lst low high = -1 := by
  induction hweq : (high - low + 1).toNat using Nat.strong_induction_on
      generalizing low high with
  | ind w ih =>
    rw [recursiveBS2Helper.eq_def]
    by_cases hnot : high < low ∨ low < 0
    · simp [hnot]
    · simp only [hnot, ↓reduceIte]
      set newmid := (low + high) / 2
      cases hget : lst[newmid.toNat]? with
      | none => simp
      | some v =>
        dsimp only
        have hv_mem : v ∈ lst := List.mem_of_getElem? hget
        have hne : key ≠ v := fun h ↦ hnotMem (h ▸ hv_mem)
        by_cases hlt : key < v
        · simp only [hne, hlt, ↓reduceIte]
          have hdec : (newmid - 1 - low + 1).toNat < w := by omega
          exact ih _ hdec low (newmid - 1) rfl
        · simp only [hne, hlt, ↓reduceIte]
          have hdec : (high - (newmid + 1) + 1).toNat < w := by omega
          exact ih _ hdec (newmid + 1) high rfl

/-- Functional correctness theorem `recursiveBS2-searches` from Section 4.1 (lines 767–776):
on a sorted list `lst` of numbers, `recursiveBS2 key lst` returns a valid index with value `key`
whenever `key ∈ lst`, and `-1` whenever `key ∉ lst`. -/
theorem recursiveBS2_searches (key : ℚ) (lst : List ℚ) (hsorted : lst.SortedLE) :
    let index := recursiveBS2 key lst
    (key ∈ lst → 0 ≤ index ∧ index.toNat < lst.length ∧ lst[index.toNat]? = some key) ∧
      (key ∉ lst → index = -1) := by
  refine ⟨fun hmem ↦ ?_, fun hnotMem ↦ ?_⟩
  · obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
    exact recursiveBS2Helper_mem_of_sortedLE hsorted (le_rfl) (by omega)
      (Int.natCast_nonneg idx) (by omega) hidx_lt hidx_eq
  · exact recursiveBS2Helper_eq_neg_one_of_notMem hnotMem 0 ((lst.length : ℤ) - 1)

/-- If `lst` is sorted and `key ∈ lst`, then `recursiveBSHelper` succeeds (`success = true`). -/
theorem recursiveBSHelper_success_of_mem {key : ℚ} {lst : List ℚ}
    (hsorted : lst.SortedLE) (hmem : key ∈ lst) :
    (recursiveBSHelper key lst 0 none ((lst.length : ℤ) - 1) 0).success = true := by
  have hsearches := (recursiveBS2_searches key lst hsorted).1 hmem
  have heq := recursiveBS_eq_recursiveBS2 key lst
  by_cases hs : (recursiveBSHelper key lst 0 none ((lst.length : ℤ) - 1) 0).success = true
  · exact hs
  · have hbs : recursiveBS key lst = -1 := by simp [recursiveBS, hs]
    rw [hbs] at heq
    exact absurd (by simpa [← heq] using hsearches.1 : (0 : ℤ) ≤ -1) (by decide)

private theorem recursiveBSHelper_mid_nonneg_of_success {key : ℚ} {lst : List ℚ}
    {lo hi : ℤ} {mid : Option ℤ} {c : ℕ} (hlo : 0 ≤ lo)
    (hsc : (recursiveBSHelper key lst lo mid hi c).success = true) :
    ∃ m' : ℤ, (recursiveBSHelper key lst lo mid hi c).mid = some m' ∧ 0 ≤ m' := by
  induction hweq : (hi - lo + 1).toNat using Nat.strong_induction_on
      generalizing lo hi mid c with
  | ind w ih =>
    rw [recursiveBSHelper.eq_def] at hsc ⊢
    by_cases hnot : hi < lo ∨ lo < 0
    · simp [hnot] at hsc
    · simp only [hnot, ↓reduceIte] at hsc ⊢
      set newmid := (lo + hi) / 2
      cases hget : lst[newmid.toNat]? with
      | none => simp [hget] at hsc
      | some v =>
        simp only [hget] at hsc ⊢
        by_cases heq : key = v
        · simp only [heq, ↓reduceIte]; exact ⟨newmid, rfl, by omega⟩
        · by_cases hlt : key < v
          · simp only [heq, hlt, ↓reduceIte] at hsc ⊢
            have hdec : (newmid - 1 - lo + 1).toNat < w := by omega
            exact ih _ hdec hlo hsc rfl
          · simp only [heq, hlt, ↓reduceIte] at hsc ⊢
            have hdec : (hi - (newmid + 1) + 1).toNat < w := by omega
            exact ih _ hdec (by omega) hsc rfl

/-- If `key ∉ lst`, then `recursiveBSHelper` terminates with `success = false`. -/
theorem recursiveBSHelper_not_success_of_notMem {key : ℚ} {lst : List ℚ} (hnotMem : key ∉ lst) :
    (recursiveBSHelper key lst 0 none ((lst.length : ℤ) - 1) 0).success = false := by
  have hneg := recursiveBS2Helper_eq_neg_one_of_notMem hnotMem 0 ((lst.length : ℤ) - 1)
  have heq : recursiveBS key lst = -1 := by
    rw [recursiveBS_eq_recursiveBS2]; exact hneg
  by_contra hs
  have hs' : (recursiveBSHelper key lst 0 none ((lst.length : ℤ) - 1) 0).success = true := by
    cases h : (recursiveBSHelper key lst 0 none ((lst.length : ℤ) - 1) 0).success <;> simp_all
  obtain ⟨m, hm, hm0⟩ := recursiveBSHelper_mid_nonneg_of_success le_rfl hs'
  have hbs : recursiveBS key lst = m := by simp [recursiveBS, hs', hm]
  rw [hbs] at heq
  omega

/-- Non-returning halving bound: `(recursiveBSHelper key lst low mid high 0).calls` is at most
`acl2Log2 (high - low + 1).toNat`. -/
theorem recursiveBSHelper_calls_le (key : ℚ) (lst : List ℚ)
    (low : ℤ) (mid : Option ℤ) (high : ℤ) :
    (recursiveBSHelper key lst low mid high 0).calls ≤ acl2Log2 (high - low + 1).toNat := by
  induction hweq : (high - low + 1).toNat using Nat.strong_induction_on
      generalizing low mid high with
  | ind w ih =>
    rw [recursiveBSHelper.eq_def]
    by_cases hnot : high < low ∨ low < 0
    · simp [hnot]
    · simp only [hnot, ↓reduceIte]
      set newmid := (low + high) / 2
      cases hget : lst[newmid.toNat]? with
      | none => simp
      | some v =>
        dsimp only
        have hw_pos : 0 < w := by omega
        by_cases heq : key = v
        · simp [heq]
        · by_cases hlt : key < v
          · simp only [heq, hlt, ↓reduceIte]
            let w' := (newmid - 1 - low + 1).toNat
            have hw'_le : w' ≤ w / 2 := by omega
            have hw'_lt : w' < w := lt_of_le_of_lt hw'_le (Nat.div_lt_self hw_pos (by decide))
            have ih' := ih w' hw'_lt low (some newmid) (newmid - 1) rfl
            rw [recursiveBSHelper_calls_shift key lst low (some newmid) (newmid - 1) 1]
            have hmono : acl2Log2 w' ≤ acl2Log2 (w / 2) := acl2Log2_mono hw'_le
            rw [acl2Log2_of_pos hw_pos]
            dsimp only
            omega
          · simp only [heq, hlt, ↓reduceIte]
            let w' := (high - (newmid + 1) + 1).toNat
            have hw'_le : w' ≤ w / 2 := by omega
            have hw'_lt : w' < w := lt_of_le_of_lt hw'_le (Nat.div_lt_self hw_pos (by decide))
            have ih' := ih w' hw'_lt (newmid + 1) (some newmid) high rfl
            rw [recursiveBSHelper_calls_shift key lst (newmid + 1) (some newmid) high 1]
            have hmono : acl2Log2 w' ≤ acl2Log2 (w / 2) := acl2Log2_mono hw'_le
            rw [acl2Log2_of_pos hw_pos]
            dsimp only
            omega

/-- Returning halving bound: when `recursiveBSHelper` finds `key`, `calls + 1` is at most
`acl2Log2 (high - low + 1).toNat`. -/
theorem recursiveBSHelper_succ_calls_le {key : ℚ} {lst : List ℚ}
    {low : ℤ} {mid : Option ℤ} {high : ℤ}
    (hs : (recursiveBSHelper key lst low mid high 0).success = true) :
    (recursiveBSHelper key lst low mid high 0).calls + 1 ≤ acl2Log2 (high - low + 1).toNat := by
  induction hweq : (high - low + 1).toNat using Nat.strong_induction_on
      generalizing low mid high with
  | ind w ih =>
    rw [recursiveBSHelper.eq_def] at hs ⊢
    by_cases hnot : high < low ∨ low < 0
    · simp [hnot] at hs
    · simp only [hnot, ↓reduceIte] at hs ⊢
      set newmid := (low + high) / 2
      cases hget : lst[newmid.toNat]? with
      | none => simp [hget] at hs
      | some v =>
        simp only [hget] at hs ⊢
        have hw_pos : 0 < w := by omega
        by_cases heq : key = v
        · simp only [heq, ↓reduceIte, zero_add]
          exact acl2Log2_pos hw_pos
        · by_cases hlt : key < v
          · simp only [heq, hlt, ↓reduceIte] at hs ⊢
            let w' := (newmid - 1 - low + 1).toNat
            have hw'_le : w' ≤ w / 2 := by omega
            have hw'_lt : w' < w := lt_of_le_of_lt hw'_le (Nat.div_lt_self hw_pos (by decide))
            have hs' : (recursiveBSHelper key lst low (some newmid) (newmid - 1) 0).success =
                true := by
              rwa [recursiveBSHelper_calls_shift key lst low (some newmid) (newmid - 1) 1] at hs
            have ih' := ih w' hw'_lt hs' rfl
            rw [recursiveBSHelper_calls_shift key lst low (some newmid) (newmid - 1) 1]
            have hmono : acl2Log2 w' ≤ acl2Log2 (w / 2) := acl2Log2_mono hw'_le
            rw [acl2Log2_of_pos hw_pos]
            dsimp only
            omega
          · simp only [heq, hlt, ↓reduceIte] at hs ⊢
            let w' := (high - (newmid + 1) + 1).toNat
            have hw'_le : w' ≤ w / 2 := by omega
            have hw'_lt : w' < w := lt_of_le_of_lt hw'_le (Nat.div_lt_self hw_pos (by decide))
            have hs' : (recursiveBSHelper key lst (newmid + 1) (some newmid) high 0).success =
                true := by
              rwa [recursiveBSHelper_calls_shift key lst (newmid + 1) (some newmid) high 1] at hs
            have ih' := ih w' hw'_lt hs' rfl
            rw [recursiveBSHelper_calls_shift key lst (newmid + 1) (some newmid) high 1]
            have hmono : acl2Log2 w' ≤ acl2Log2 (w / 2) := acl2Log2_mono hw'_le
            rw [acl2Log2_of_pos hw_pos]
            dsimp only
            omega

end Papers.arxiv_2205_11700
