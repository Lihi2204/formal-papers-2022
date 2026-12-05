module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaked R. J. Sayedoff, Ofer Strichman,
   "Regression verification of unbalanced recursive functions with multiple calls (long
   version)", arXiv:2207.14364, https://arxiv.org/abs/2207.14364. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_14364.Examples

/-!
# Incompleteness Witnesses and Multi-Path Examples (Sections 4–5)

This module formalizes Examples 5–6 (Section 4) and the multi-path conditioned Fibonacci pair
(Section 5, Fig. `fig:f1f2cond`) from Chaked R. J. Sayedoff and Ofer Strichman, *Regression
verification of unbalanced recursive functions with multiple calls (long version)*
(`arXiv:2207.14364`), together with intended-domain witnesses for Proposition 3 (`fullPartEq_sound`)
and Algorithm 4 (`provePartEq_sound`).

## Main definitions

- `switch1`, `switch2`: Example 5 (`fig:f1f2switch`) — equivalent Fibonacci functions with an
  alternating polarity flag/mode demonstrating UF-abstraction incompleteness.
- `red1`, `red2`, `redDeepUnroll`: Example 6 (`fig:redundentcalls`) — equivalent Fibonacci
  functions with redundant recursive calls.
- `cond1`, `cond2`, `cond1BasePath`, `cond1RecPath`, `cond2BasePath`, `cond2EvenPath`,
  `cond2OddPath`: Section 5 (`fig:f1f2cond`) — multi-path parity-conditioned Fibonacci functions
  and their top-frame path partition.

## Main results

- `switch1_switch2_sem_eq`, `switch1_switch2_unroll_fails_stepEquiv`: Example 5 (`fig:f1f2switch`).
- `red1_red2_sem_eq`, `red1_red2_shallow_not_sync`, `red1_red2_deep_sync_on_ge_five`,
  `red1_red2_deep_fails_stepEquiv_at_six`: Example 6 (`fig:redundentcalls`).
- `cond1_cond2_partialEquiv_via_provePartEq`, `cond1_cond2_partialEquiv_via_fullPartEq`,
  `cond1_cond2_sem_eq`: Section 5 (`fig:f1f2cond`) proved via Algorithm 4 (`provePartEq_sound`)
  and Proposition 3 (`fullPartEq_sound`).
-/

public section

namespace Papers.arxiv_2207_14364

/-! ### Example 5 (`fig:f1f2switch`): Polarity-switching incompleteness witness -/

section Example5

/-- Function `m1` from Fig. `fig:f1f2switch`. -/
@[expose]
def switch1 : RecFun (ℤ × Bool) ℤ where
  body p :=
    if p.1 < 1 then pure 0
    else if p.1 = 1 then pure 1
    else
      (call (p.1 - 1, !p.2)).bind fun r1 ↦
      (call (p.1 - 2, !p.2)).bind fun r2 ↦
        pure (r1 + r2)

/-- Function `m2` from Fig. `fig:f1f2switch`. -/
@[expose]
def switch2 : RecFun (ℤ × Bool) ℤ where
  body p :=
    if p.1 < 1 then pure 0
    else if p.1 = 1 ∨ p.1 = 2 then pure 1
    else if p.2 then
      (call (p.1 - 2, !p.2)).bind fun r1 ↦
      (call (p.1 - 2, !p.2)).bind fun r2 ↦
      (call (p.1 - 3, !p.2)).bind fun r3 ↦
        pure (r1 + r2 + r3)
    else
      (call (p.1 - 1, !p.2)).bind fun r1 ↦
      (call (p.1 - 2, !p.2)).bind fun r2 ↦
        pure (r1 + r2)

private theorem intFib_mem_evalApprox_switch1 (k : ℕ) :
    ∀ p : ℤ × Bool, p.1 ≤ k + 1 → intFib p.1 ∈ evalApprox switch1 (k + 1) p := by
  induction k with
  | zero =>
    rintro ⟨n, b⟩ hn
    rw [evalApprox_succ]
    by_cases h1 : n < 1
    · simp [switch1, h1, intFib_of_lt_one h1]
    · have h2 : n = 1 := by omega
      subst h2
      simp [switch1, intFib_one]
  | succ k ih =>
    rintro ⟨n, b⟩ hn
    rw [evalApprox_succ]
    by_cases h1 : n < 1
    · simp [switch1, h1, intFib_of_lt_one h1]
    · by_cases h2 : n = 1
      · subst h2
        simp [switch1, intFib_one]
      · simp only [switch1, ite_eq_right h1, ite_eq_right h2, evalBodyPart_liftBind,
          evalBodyPart_pure, Part.mem_bind_iff, Part.mem_some_iff]
        exact ⟨intFib (n - 1), ih (n - 1, !b) (by omega),
          intFib (n - 2), ih (n - 2, !b) (by omega), intFib_rec (by omega)⟩

private theorem intFib_mem_evalApprox_switch2 (k : ℕ) :
    ∀ p : ℤ × Bool, p.1 ≤ k + 2 → intFib p.1 ∈ evalApprox switch2 (k + 1) p := by
  induction k with
  | zero =>
    rintro ⟨n, b⟩ hn
    rw [evalApprox_succ]
    by_cases h1 : n < 1
    · simp [switch2, h1, intFib_of_lt_one h1]
    · have h2 : n = 1 ∨ n = 2 := by omega
      simp only [switch2, ite_eq_right h1, ite_eq_left h2, evalBodyPart_pure, Part.mem_some_iff]
      rcases h2 with rfl | rfl
      · exact intFib_one
      · exact intFib_two
  | succ k ih =>
    rintro ⟨n, b⟩ hn
    rw [evalApprox_succ]
    by_cases h1 : n < 1
    · simp [switch2, h1, intFib_of_lt_one h1]
    · by_cases h2 : n = 1 ∨ n = 2
      · simp only [switch2, ite_eq_right h1, ite_eq_left h2, evalBodyPart_pure, Part.mem_some_iff]
        rcases h2 with rfl | rfl
        · exact intFib_one
        · exact intFib_two
      · cases b with
        | true =>
          simp only [switch2, ite_eq_right h1, ite_eq_right h2, ite_true, evalBodyPart_liftBind,
            evalBodyPart_pure, Part.mem_bind_iff, Part.mem_some_iff]
          exact ⟨intFib (n - 2), ih (n - 2, false) (by omega),
            intFib (n - 2), ih (n - 2, false) (by omega),
            intFib (n - 3), ih (n - 3, false) (by omega), intFib_rec3 (by omega)⟩
        | false =>
          simp only [switch2, ite_eq_right h1, ite_eq_right h2, Bool.false_eq_true, ite_false,
            evalBodyPart_liftBind, evalBodyPart_pure, Part.mem_bind_iff, Part.mem_some_iff]
          exact ⟨intFib (n - 1), ih (n - 1, true) (by omega),
            intFib (n - 2), ih (n - 2, true) (by omega), intFib_rec (by omega)⟩

/-- `switch1` and `switch2` are semantically equivalent (both compute `intFib p.1`). -/
theorem switch1_switch2_sem_eq : sem switch1 = sem switch2 := by
  funext ⟨n, b⟩
  have h1 : intFib n ∈ sem switch1 (n, b) :=
    (mem_sem_iff_exists_evalApprox switch1 _ _).mpr
      ⟨n.toNat + 1, intFib_mem_evalApprox_switch1 n.toNat (n, b) (by omega)⟩
  have h2 : intFib n ∈ sem switch2 (n, b) :=
    (mem_sem_iff_exists_evalApprox switch2 _ _).mpr
      ⟨n.toNat + 1, intFib_mem_evalApprox_switch2 n.toNat (n, b) (by omega)⟩
  rw [Part.eq_some_iff.mpr h1, Part.eq_some_iff.mpr h2]

/-- **Example 5 (`fig:f1f2switch`, L763)**: although `switch1` and `switch2` are equivalent,
unrolling `m1(n - 1, !flag)` once fails the UF step-case check on `(n, true)` (`n ≥ 4`) because
the unrolled calls have polarity `true` whereas `m2`'s calls have polarity `false`. -/
theorem switch1_switch2_unroll_fails_stepEquiv (n : ℤ) (hn : 4 ≤ n) :
    ¬ ∀ uf : ℤ × Bool → ℤ,
      evalFlat (unrollBody fibUnroll.left switch1 (n, true)) uf =
        evalFlat (unrollBody fibUnroll.right switch2 (n, true)) uf := by
  intro hall
  have h := hall (fun p ↦ if p.2 then 1 else 0)
  have h1 : ¬ n < 1 := by omega
  have h2 : ¬ n = 1 := by omega
  have h22 : ¬ n = 2 := by omega
  have h3 : ¬ n - 1 < 1 := by omega
  have h4 : ¬ n - 1 = 1 := by omega
  simp [unrollBody_apply, switch1, switch2, h1, h2, h22, h3, h4] at h

end Example5

/-! ### Example 6 (`fig:redundentcalls`): Redundant recursive calls -/

section Example6

/-- Function `t1` from Fig. `fig:redundentcalls`. -/
@[expose]
def red1 : RecFun ℤ ℤ where
  body n :=
    if n < 1 then pure 0
    else if n = 1 then pure 1
    else (call (n - 1)).bind fun r1 ↦ (call (n - 2)).bind fun r2 ↦ pure (r1 + r2)

/-- Function `t2` from Fig. `fig:redundentcalls` (computes `r1, r2, r3` unconditionally, then
selects `r2 + r2 + r3` for even `n` and `r1 + r2` for odd `n`). -/
@[expose]
def red2 : RecFun ℤ ℤ where
  body n :=
    if n < 1 then pure 0
    else if n = 1 ∨ n = 2 then pure 1
    else
      (call (n - 1)).bind fun r1 ↦
      (call (n - 2)).bind fun r2 ↦
      (call (n - 3)).bind fun r3 ↦
        if n % 2 = 0 then pure (r2 + r2 + r3) else pure (r1 + r2)

/-- Deeper unrolling pair for `(red1, red2)`: expand both calls of `t1` once and expand `t2(n - 1)`
once, equalizing leaf call sets to `{n - 2, n - 3, n - 4}` for `n ≥ 5`. -/
@[expose]
def redDeepUnroll : UnrollPair where
  left := UnrollPlan.ofList [.once, .once]
  right := UnrollPlan.ofList [.once, .stop, .stop]

private theorem intFib_mem_evalApprox_red1 (k : ℕ) :
    ∀ n : ℤ, n ≤ k + 1 → intFib n ∈ evalApprox red1 (k + 1) n := by
  induction k with
  | zero =>
    intro n hn
    rw [evalApprox_succ]
    by_cases h1 : n < 1
    · simp [red1, h1, intFib_of_lt_one h1]
    · have h2 : n = 1 := by omega
      subst h2
      simp [red1, intFib_one]
  | succ k ih =>
    intro n hn
    rw [evalApprox_succ]
    by_cases h1 : n < 1
    · simp [red1, h1, intFib_of_lt_one h1]
    · by_cases h2 : n = 1
      · subst h2
        simp [red1, intFib_one]
      · simp only [red1, ite_eq_right h1, ite_eq_right h2, evalBodyPart_liftBind,
          evalBodyPart_pure, Part.mem_bind_iff, Part.mem_some_iff]
        exact ⟨intFib (n - 1), ih (n - 1) (by omega), intFib (n - 2), ih (n - 2) (by omega),
          intFib_rec (by omega)⟩

private theorem intFib_mem_evalApprox_red2 (k : ℕ) :
    ∀ n : ℤ, n ≤ k + 2 → intFib n ∈ evalApprox red2 (k + 1) n := by
  induction k with
  | zero =>
    intro n hn
    rw [evalApprox_succ]
    by_cases h1 : n < 1
    · simp [red2, h1, intFib_of_lt_one h1]
    · have h2 : n = 1 ∨ n = 2 := by omega
      simp only [red2, ite_eq_right h1, ite_eq_left h2, evalBodyPart_pure, Part.mem_some_iff]
      rcases h2 with rfl | rfl
      · exact intFib_one
      · exact intFib_two
  | succ k ih =>
    intro n hn
    rw [evalApprox_succ]
    by_cases h1 : n < 1
    · simp [red2, h1, intFib_of_lt_one h1]
    · by_cases h2 : n = 1 ∨ n = 2
      · simp only [red2, ite_eq_right h1, ite_eq_left h2, evalBodyPart_pure, Part.mem_some_iff]
        rcases h2 with rfl | rfl
        · exact intFib_one
        · exact intFib_two
      · simp only [red2, ite_eq_right h1, ite_eq_right h2, evalBodyPart_liftBind,
          Part.mem_bind_iff]
        refine ⟨intFib (n - 1), ih (n - 1) (by omega), intFib (n - 2), ih (n - 2) (by omega),
          intFib (n - 3), ih (n - 3) (by omega), ?_⟩
        by_cases he : n % 2 = 0
        · simp only [ite_eq_left he, evalBodyPart_pure, Part.mem_some_iff]
          exact intFib_rec3 (by omega)
        · simp only [ite_eq_right he, evalBodyPart_pure, Part.mem_some_iff]
          exact intFib_rec (by omega)

/-- `red1` and `red2` are semantically equivalent (both compute `intFib n`). -/
theorem red1_red2_sem_eq : sem red1 = sem red2 := by
  funext n
  have h1 : intFib n ∈ sem red1 n :=
    (mem_sem_iff_exists_evalApprox red1 _ _).mpr
      ⟨n.toNat + 1, intFib_mem_evalApprox_red1 n.toNat n (by omega)⟩
  have h2 : intFib n ∈ sem red2 n :=
    (mem_sem_iff_exists_evalApprox red2 _ _).mpr
      ⟨n.toNat + 1, intFib_mem_evalApprox_red2 n.toNat n (by omega)⟩
  rw [Part.eq_some_iff.mpr h1, Part.eq_some_iff.mpr h2]

/-- Example 6 (`fig:redundentcalls`): the shallow unrolling `fibUnroll` fails to equalize leaf
call sets at `n = 4` because of the redundant call `t2(n - 1)`. -/
theorem red1_red2_shallow_not_sync (uf : ℤ → ℤ) :
    callSet (unrollBody fibUnroll.left red1 4) uf ≠
      callSet (unrollBody fibUnroll.right red2 4) uf := by
  intro heq
  have h3 : (3 : ℤ) ∈ callSet (unrollBody fibUnroll.right red2 4) uf := by
    simp [red2]
  rw [← heq] at h3
  simp [unrollBody_apply, red1] at h3

/-- Formalization note on Example 6 (`fig:redundentcalls`, `main.tex:769`): unrolling both calls
of `t1` once and `t2(n - 1)` once (`redDeepUnroll`) actually does equalize the leaf call sets to
`{n - 2, n - 3, n - 4}` for all `n ≥ 5`, yet the UF step-case check still fails on even `n ≥ 6`
because `t2` discards `r1`. -/
theorem red1_red2_deep_sync_on_ge_five :
    IsSyncUnrollingOn red1 red2 redDeepUnroll { n : ℤ | 5 ≤ n } := by
  rw [isSyncUnrollingOn_iff]
  intro n hn uf
  have hn5 : 5 ≤ n := hn
  have h1 : ¬ n < 1 := by omega
  have h2 : ¬ n = 1 := by omega
  have h2' : ¬ (n = 1 ∨ n = 2) := by omega
  have h3 : ¬ n - 1 < 1 := by omega
  have h4 : ¬ n - 1 = 1 := by omega
  have h4' : ¬ (n - 1 = 1 ∨ n - 1 = 2) := by omega
  have h5 : ¬ n - 2 < 1 := by omega
  have h6 : ¬ n - 2 = 1 := by omega
  have hs1 : n - 1 - 1 = n - 2 := by omega
  have hs2 : n - 1 - 2 = n - 3 := by omega
  have hs3 : n - 1 - 3 = n - 4 := by omega
  have hs4 : n - 2 - 1 = n - 3 := by omega
  have hs5 : n - 2 - 2 = n - 4 := by omega
  ext a
  by_cases he : n % 2 = 0
  · have he1 : ¬ (n - 1) % 2 = 0 := by omega
    simp only [mem_callSet_iff, unrollBody_apply, redDeepUnroll, UnrollPlan.ofList_child,
      red1, red2, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2', ite_eq_right h3,
      ite_eq_right h4, ite_eq_right h4', ite_eq_right h5, ite_eq_right h6, ite_eq_left he,
      ite_eq_right he1, unrollBodyAux_liftBind, unrollBodyAux_pure,
      unrollChild_once, unrollChild_stop, callList_bind, callList_pure,
      callList_call, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, hs1, hs2, hs3, hs4, hs5, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  · have he1 : (n - 1) % 2 = 0 := by omega
    simp only [mem_callSet_iff, unrollBody_apply, redDeepUnroll, UnrollPlan.ofList_child,
      red1, red2, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2', ite_eq_right h3,
      ite_eq_right h4, ite_eq_right h4', ite_eq_right h5, ite_eq_right h6, ite_eq_right he,
      ite_eq_left he1, unrollBodyAux_liftBind, unrollBodyAux_pure,
      unrollChild_once, unrollChild_stop, callList_bind, callList_pure,
      callList_call, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, hs1, hs2, hs3, hs4, hs5, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto

/-- On even `n = 6`, the deep sync-unrolling `redDeepUnroll` still fails the UF step-case check
because `t2` discards the unrolled `r1` result. -/
theorem red1_red2_deep_fails_stepEquiv_at_six :
    ¬ ∀ uf : ℤ → ℤ,
      evalFlat (unrollBody redDeepUnroll.left red1 6) uf =
        evalFlat (unrollBody redDeepUnroll.right red2 6) uf := by
  intro hall
  have h := hall (fun k ↦ if k = 4 then 1 else 0)
  simp [unrollBody_apply, redDeepUnroll, red1, red2] at h

end Example6

/-! ### Section 5 (Fig. `fig:f1f2cond`): Multi-path conditioned Fibonacci via `(FULL-PART-EQ)` -/

section Section5Example

/-- Function `h1` from Fig. `fig:f1f2cond`. -/
@[expose]
def cond1 : RecFun ℤ ℤ where
  body n :=
    if n < 1 then pure 0
    else if n = 1 then pure 1
    else (call (n - 1)).bind fun r1 ↦ (call (n - 2)).bind fun r2 ↦ pure (r1 + r2)

/-- Function `h2` from Fig. `fig:f1f2cond` (parity-conditioned step, matching the figure caption:
even `n ≥ 2` uses `h2(n - 1) + h2(n - 2)`, odd `n ≥ 2` uses `h2(n - 2) + h2(n - 2) + h2(n - 3)`). -/
@[expose]
def cond2 : RecFun ℤ ℤ where
  body n :=
    if n < 1 then pure 0
    else if n = 1 then pure 1
    else if n % 2 = 0 then
      (call (n - 1)).bind fun r1 ↦ (call (n - 2)).bind fun r2 ↦ pure (r1 + r2)
    else
      (call (n - 2)).bind fun r1 ↦
      (call (n - 2)).bind fun r2 ↦
      (call (n - 3)).bind fun r3 ↦
        pure (r1 + r2 + r3)

/-- Top-frame base-case path domain of `cond1`. -/
@[expose]
def cond1BasePath : Set ℤ := { n | n ≤ 1 }

/-- Recursive top-frame path domain of `cond1`. -/
@[expose]
def cond1RecPath : Set ℤ := { n | 2 ≤ n }

/-- Base-case path domain of `cond2`. -/
@[expose]
def cond2BasePath : Set ℤ := { n | n ≤ 1 }

/-- Even recursive path domain of `cond2`. -/
@[expose]
def cond2EvenPath : Set ℤ := { n | 2 ≤ n ∧ n % 2 = 0 }

/-- Odd recursive path domain of `cond2`. -/
@[expose]
def cond2OddPath : Set ℤ := { n | 2 ≤ n ∧ n % 2 ≠ 0 }

private theorem intFib_mem_evalApprox_cond1 (k : ℕ) :
    ∀ n : ℤ, n ≤ k + 1 → intFib n ∈ evalApprox cond1 (k + 1) n :=
  intFib_mem_evalApprox_red1 k

private theorem intFib_mem_evalApprox_cond2 (k : ℕ) :
    ∀ n : ℤ, n ≤ k + 1 → intFib n ∈ evalApprox cond2 (k + 1) n := by
  induction k with
  | zero =>
    intro n hn
    rw [evalApprox_succ]
    by_cases h1 : n < 1
    · simp [cond2, h1, intFib_of_lt_one h1]
    · have h2 : n = 1 := by omega
      subst h2
      simp [cond2, intFib_one]
  | succ k ih =>
    intro n hn
    rw [evalApprox_succ]
    by_cases h1 : n < 1
    · simp [cond2, h1, intFib_of_lt_one h1]
    · by_cases h2 : n = 1
      · subst h2
        simp [cond2, intFib_one]
      · by_cases he : n % 2 = 0
        · simp only [cond2, ite_eq_right h1, ite_eq_right h2, ite_eq_left he,
            evalBodyPart_liftBind, evalBodyPart_pure, Part.mem_bind_iff, Part.mem_some_iff]
          exact ⟨intFib (n - 1), ih (n - 1) (by omega),
            intFib (n - 2), ih (n - 2) (by omega), intFib_rec (by omega)⟩
        · simp only [cond2, ite_eq_right h1, ite_eq_right h2, ite_eq_right he,
            evalBodyPart_liftBind, evalBodyPart_pure, Part.mem_bind_iff, Part.mem_some_iff]
          exact ⟨intFib (n - 2), ih (n - 2) (by omega),
            intFib (n - 2), ih (n - 2) (by omega),
            intFib (n - 3), ih (n - 3) (by omega), intFib_rec3 (by omega)⟩

private theorem cond1_baseInputs : baseInputs cond1 = { n : ℤ | n ≤ 1 } := by
  ext n
  simp only [mem_baseInputs_iff, isBaseInput_iff, Set.mem_ofPred_eq]
  by_cases h1 : n < 1
  · simp only [cond1, ite_eq_left h1]
    exact ⟨fun _ ↦ by omega, fun _ ↦ ⟨0, rfl⟩⟩
  · by_cases h2 : n = 1
    · simp only [cond1, ite_eq_right h1, ite_eq_left h2]
      exact ⟨fun _ ↦ by omega, fun _ ↦ ⟨1, rfl⟩⟩
    · simp only [cond1, ite_eq_right h1, ite_eq_right h2]
      constructor
      · rintro ⟨v, hv⟩
        rw [← Cslib.FreeM.liftBind_eq, ← Cslib.FreeM.pure_eq_pure] at hv
        cases hv
      · omega

private theorem cond2_baseInputs : baseInputs cond2 = { n : ℤ | n ≤ 1 } := by
  ext n
  simp only [mem_baseInputs_iff, isBaseInput_iff, Set.mem_ofPred_eq]
  by_cases h1 : n < 1
  · simp only [cond2, ite_eq_left h1]
    exact ⟨fun _ ↦ by omega, fun _ ↦ ⟨0, rfl⟩⟩
  · by_cases h2 : n = 1
    · simp only [cond2, ite_eq_right h1, ite_eq_left h2]
      exact ⟨fun _ ↦ by omega, fun _ ↦ ⟨1, rfl⟩⟩
    · by_cases he : n % 2 = 0
      · simp only [cond2, ite_eq_right h1, ite_eq_right h2, ite_eq_left he]
        constructor
        · rintro ⟨v, hv⟩
          rw [← Cslib.FreeM.liftBind_eq, ← Cslib.FreeM.pure_eq_pure] at hv
          cases hv
        · omega
      · simp only [cond2, ite_eq_right h1, ite_eq_right h2, ite_eq_right he]
        constructor
        · rintro ⟨v, hv⟩
          rw [← Cslib.FreeM.liftBind_eq, ← Cslib.FreeM.pure_eq_pure] at hv
          cases hv
        · omega

/-- **Section 5 (`fig:f1f2cond`, Proposition 3 direct witness)**: partial equivalence of `cond1`
and `cond2` proved directly via `fullPartEq_sound` using the `partDomain` rule of Eq.
`(FULL-PART-EQ)`. -/
theorem cond1_cond2_partialEquiv_via_fullPartEq : PartialEquiv cond1 cond2 := by
  classical
  let CF₁ : Set (Set ℤ) := {cond1BasePath, cond1RecPath}
  let CF₂ : Set (Set ℤ) := {cond2BasePath, cond2EvenPath, cond2OddPath}
  let findSU : Set ℤ → Set ℤ → UnrollPair :=
    fun _ p₂ ↦ if p₂ = cond2OddPath then fibUnroll else ⟨UnrollPlan.rootOnly, UnrollPlan.rootOnly⟩
  let basePred : Set ℤ → Set ℤ → Set ℤ :=
    fun _ _ ↦ { n : ℤ | n ≤ 2 }
  refine fullPartEq_sound CF₁ CF₂ ?_ ?_ findSU basePred ?_ ?_
  · intro n
    by_cases h : n ≤ 1
    · exact ⟨cond1BasePath, Set.mem_insert _ _, h⟩
    · exact ⟨cond1RecPath, Set.mem_insert_of_mem _ rfl, by simp [cond1RecPath]; omega⟩
  · intro n
    by_cases h : n ≤ 1
    · exact ⟨cond2BasePath, Set.mem_insert _ _, h⟩
    · by_cases he : n % 2 = 0
      · exact ⟨cond2EvenPath, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
          by simp [cond2EvenPath]; omega⟩
      · exact ⟨cond2OddPath, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl),
          by simp [cond2OddPath]; omega⟩
  · intro p₁ _ p₂ _
    rw [pathBaseEquivOn_iff, partialEquivOn_iff]
    intro n hn y₁ y₂ h₁ h₂
    rw [sem_unroll] at h₁ h₂
    have hn2 : n ≤ 2 := hn.2
    have hm1 : intFib n ∈ sem cond1 n :=
      (mem_sem_iff_exists_evalApprox cond1 n _).mpr ⟨2, intFib_mem_evalApprox_cond1 1 n hn2⟩
    have hm2 : intFib n ∈ sem cond2 n :=
      (mem_sem_iff_exists_evalApprox cond2 n _).mpr ⟨2, intFib_mem_evalApprox_cond2 1 n hn2⟩
    rw [Part.mem_unique h₁ hm1, Part.mem_unique h₂ hm2]
  · intro p₁ _ p₂ hp₂
    rw [pathStepEquivOn_iff]
    intro n hn uf
    have hgt : 3 ≤ n := by
      have hnb : ¬ n ≤ 2 := hn.2
      omega
    have hmem2 : n ∈ p₂ := by
      have hp : n ∈ partDomain cond1 cond2 p₂ := hn.1.2
      simp only [mem_partDomain_iff, cond1_baseInputs, cond2_baseInputs, Set.mem_ofPred_eq] at hp
      rcases hp with (h | h) | h
      · omega
      · omega
      · exact h
    rcases hp₂ with rfl | rfl | rfl
    · have hle : n ≤ 1 := hmem2
      omega
    · have hne_odd : cond2EvenPath ≠ cond2OddPath := by
        intro heq
        have h2 : (2 : ℤ) ∈ cond2EvenPath := ⟨by omega, by omega⟩
        rw [heq] at h2
        simp [cond2OddPath] at h2
      have he : n % 2 = 0 := hmem2.2
      have h1 : ¬ n < 1 := by omega
      have h2 : ¬ n = 1 := by omega
      simp [findSU, hne_odd, cond1, cond2, h1, h2, he]
    · have ho : ¬ n % 2 = 0 := hmem2.2
      have h1 : ¬ n < 1 := by omega
      have h2 : ¬ n = 1 := by omega
      have h3 : ¬ n - 1 < 1 := by omega
      have h4 : ¬ n - 1 = 1 := by omega
      have hs1 : n - 1 - 1 = n - 2 := by omega
      have hs2 : n - 1 - 2 = n - 3 := by omega
      simp [findSU, unrollBody_apply, cond1, cond2, h1, h2, h3, h4, ho, hs1, hs2]
      omega

/-- **Section 5 (`fig:f1f2cond`, Algorithm 4 witness)**: partial equivalence of `cond1` and
`cond2` proved directly via Algorithm 4 (`provePartEq_sound`), skipping infeasible path pairs. -/
theorem cond1_cond2_partialEquiv_via_provePartEq : PartialEquiv cond1 cond2 := by
  classical
  let paths₁ : List (Set ℤ) := [cond1BasePath, cond1RecPath]
  let paths₂ : List (Set ℤ) := [cond2BasePath, cond2EvenPath, cond2OddPath]
  let isFeas : Set ℤ → Set ℤ → Bool :=
    fun p₁ p₂ ↦ decide ((p₁ ∩ p₂).Nonempty)
  let findSU : Set ℤ → Set ℤ → UnrollPair :=
    fun _ p₂ ↦ if p₂ = cond2OddPath then fibUnroll else ⟨UnrollPlan.rootOnly, UnrollPlan.rootOnly⟩
  let basePred : Set ℤ → Set ℤ → UnrollPair → Set ℤ :=
    fun _ _ _ ↦ { n : ℤ | n ≤ 2 }
  refine provePartEq_sound
    (paths₁ := paths₁) (paths₂ := paths₂)
    (isFeasible := isFeas) (findSU := findSU) (basePred := basePred)
    (checkBase := fun _ _ _ _ ↦ true) (checkStep := fun _ _ _ _ ↦ true)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro n
    by_cases h : n ≤ 1
    · exact ⟨cond1BasePath, by simp [paths₁], h⟩
    · exact ⟨cond1RecPath, by simp [paths₁], by simp [cond1RecPath]; omega⟩
  · intro n
    by_cases h : n ≤ 1
    · exact ⟨cond2BasePath, by simp [paths₂], h⟩
    · by_cases he : n % 2 = 0
      · exact ⟨cond2EvenPath, by simp [paths₂], by simp [cond2EvenPath]; omega⟩
      · exact ⟨cond2OddPath, by simp [paths₂], by simp [cond2OddPath]; omega⟩
  · intro p₁ _ p₂ _ hne
    simp [isFeas, hne]
  · intro p₁ _ p₂ _
    dsimp only
    intro _
    rw [pathBaseEquivOn_iff, partialEquivOn_iff]
    intro n hn y₁ y₂ h₁ h₂
    rw [sem_unroll] at h₁ h₂
    have hn2 : n ≤ 2 := hn.2
    have hm1 : intFib n ∈ sem cond1 n :=
      (mem_sem_iff_exists_evalApprox cond1 n _).mpr ⟨2, intFib_mem_evalApprox_cond1 1 n hn2⟩
    have hm2 : intFib n ∈ sem cond2 n :=
      (mem_sem_iff_exists_evalApprox cond2 n _).mpr ⟨2, intFib_mem_evalApprox_cond2 1 n hn2⟩
    rw [Part.mem_unique h₁ hm1, Part.mem_unique h₂ hm2]
  · intro p₁ _ p₂ hp₂
    dsimp only
    intro _
    rw [pathStepEquivOn_iff]
    intro n hn uf
    have hgt : 3 ≤ n := by
      have hnb : ¬ n ≤ 2 := hn.2
      omega
    have hp2 : p₂ = cond2BasePath ∨ p₂ = cond2EvenPath ∨ p₂ = cond2OddPath := by
      simpa [paths₂] using hp₂
    rcases hp2 with rfl | rfl | rfl
    · have hle : n ≤ 1 := hn.1.2
      omega
    · have hne_odd : cond2EvenPath ≠ cond2OddPath := by
        intro heq
        have h2 : (2 : ℤ) ∈ cond2EvenPath := ⟨by omega, by omega⟩
        rw [heq] at h2
        simp [cond2OddPath] at h2
      have he : n % 2 = 0 := hn.1.2.2
      have h1 : ¬ n < 1 := by omega
      have h2 : ¬ n = 1 := by omega
      simp [findSU, hne_odd, cond1, cond2, h1, h2, he]
    · have ho : ¬ n % 2 = 0 := hn.1.2.2
      have h1 : ¬ n < 1 := by omega
      have h2 : ¬ n = 1 := by omega
      have h3 : ¬ n - 1 < 1 := by omega
      have h4 : ¬ n - 1 = 1 := by omega
      have hs1 : n - 1 - 1 = n - 2 := by omega
      have hs2 : n - 1 - 2 = n - 3 := by omega
      simp [findSU, unrollBody_apply, cond1, cond2, h1, h2, h3, h4, ho, hs1, hs2]
      omega
  · exact provePartEq_eq_true_of_const paths₁ paths₂ isFeas findSU basePred

/-- Total semantic equivalence of `cond1` and `cond2` (`sem cond1 = sem cond2`). -/
theorem cond1_cond2_sem_eq : sem cond1 = sem cond2 := by
  refine sem_eq_of_partialEquiv_of_dom cond1_cond2_partialEquiv_via_provePartEq ?_ ?_
  · intro n
    exact Part.dom_iff_mem.mpr ⟨intFib n,
      (mem_sem_iff_exists_evalApprox cond1 n _).mpr ⟨n.toNat + 1,
        intFib_mem_evalApprox_cond1 n.toNat n (by omega)⟩⟩
  · intro n
    exact Part.dom_iff_mem.mpr ⟨intFib n,
      (mem_sem_iff_exists_evalApprox cond2 n _).mpr ⟨n.toNat + 1,
        intFib_mem_evalApprox_cond2 n.toNat n (by omega)⟩⟩

end Section5Example

end Papers.arxiv_2207_14364
