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

public import Papers.arxiv_2207_14364.Soundness
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Single-Path Examples and Non-Vacuity Witnesses (Sections 2–4)

This module formalizes Examples 1–4 from Chaked R. J. Sayedoff and Ofer Strichman,
*Regression verification of unbalanced recursive functions with multiple calls (long version)*
(`arXiv:2207.14364`), serving both as exact reproductions of the paper's single-path case studies
and as intended-domain joint non-vacuity witnesses for `(PART-EQ)`, `(PATH-PART-EQ)`,
Proposition 1, Proposition 2, and Algorithms 1–3 in `Papers.arxiv_2207_14364.Soundness`.
Examples 5–6 and Section 5 (`fig:f1f2cond`) live in `Papers.arxiv_2207_14364.MultiPathExamples`.

## Main definitions

- `intFib`: integer-domain Fibonacci reference function (`0` for `n < 1`, `Nat.fib n.toNat` else).
- `sum1`, `sum2`: Example 1 (`ex:main`, Fig. `fig:sump`) — synchronized summation functions.
- `fib1`, `fib2`, `fibUnroll`: Example 2 (`ex:unroll`, Figs. `fig:f1f2`, `fig:f1f2cgunrolled`,
  `fig:gbc-1`, `fig:f1f2bc`, `fig:f1f2unrolled`) and Example 4 (`fig:f1f2susetup`).
- `pascal1`, `pascal2`, `pascalUnroll`: Example 3 (`fig:pascal`) — Pascal's triangle functions
  with unbounded recursion depth inside the base-case domain.

## Main results

- `sum1_ge_input`, `sum1_sum2_inSync`, `sum1_sum2_partialEquiv`, `sum1_sum2_sem_eq`:
  Eq. (1) Hoare witness and Example 1 via `(PART-EQ)`.
- `fib1_fib2_not_inSync`, `fib1_call_three_no_related`, `fib1_naturalBaseCase`, `fib1_bcpc`,
  `fib2_bcpc`, `fib_baseCaseDomain`, `fib_stepCaseDomain`, `fib1_fib2_isSyncUnrolling`,
  `fib1_fib2_unroll_not_inSync_at_three`, `fib1_fib2_partialEquiv`,
  `fib1_fib2_partialEquiv_via_pathPremises`, `fib1_fib2_sem_eq`:
  Example 2 via Propositions 1 and 2, `DepthBoundedSymExec`, and `SymExecCover`.
- `fib_findSyncUnrolling_witness`, `fib_findSyncUnrolling_blocked_le_five`: Example 4
  (`fig:f1f2susetup`) exact threshold analysis (`6 ≤ n` vs `n ≤ 5`).
- `pascal1_pascal2_isSyncUnrolling`, `pascal1_pascal2_partialEquiv`, `pascal1_pascal2_sem_eq`,
  `pascal_bcpc_unbounded_depth`, `pascal_not_depthBoundedSymExec`: Example 3 (`fig:pascal`).
-/

public section

namespace Papers.arxiv_2207_14364

/-! ### Shared arithmetic helpers for total-value verification -/

private def intSum (n : ℤ) : ℤ :=
  if n ≤ 1 then n else (n.toNat * (n.toNat + 1) / 2 : ℕ)

private theorem intSum_rec {n : ℤ} (hn : ¬ n ≤ 1) :
    intSum n = n + intSum (n - 1) := by
  have h2 : 2 ≤ n := by omega
  unfold intSum
  rw [ite_eq_right hn]
  by_cases hm : n - 1 ≤ 1
  · have hn2 : n = 2 := by omega
    subst hn2
    decide
  · rw [ite_eq_right hm]
    have hk : n.toNat = (n - 1).toNat + 1 := by omega
    set m : ℕ := (n - 1).toNat
    have hnat : (m + 1) * (m + 2) / 2 = (m + 1) + m * (m + 1) / 2 := by
      have heven : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
      rcases heven with ⟨q, hq⟩
      have hmul : (m + 1) * (m + 2) = 2 * ((m + 1) + q) := by
        nlinarith
      rw [hmul, hq]
      omega
    have hcast : ((n.toNat * (n.toNat + 1) / 2 : ℕ) : ℤ) =
        n + ((m * (m + 1) / 2 : ℕ) : ℤ) := by
      rw [hk, hnat]
      push_cast
      omega
    exact hcast

/-- Integer-domain Fibonacci reference function (`0` for `n < 1`, `Nat.fib n.toNat` otherwise). -/
@[expose]
def intFib (n : ℤ) : ℤ :=
  if n < 1 then 0 else (Nat.fib n.toNat : ℤ)

/-- `intFib n = 0` for `n < 1`. -/
theorem intFib_of_lt_one {n : ℤ} (h : n < 1) : intFib n = 0 := by
  simp [intFib, h]

/-- `intFib 1 = 1`. -/
theorem intFib_one : intFib 1 = 1 := by
  decide

/-- `intFib 2 = 1`. -/
theorem intFib_two : intFib 2 = 1 := by
  decide

/-- Standard two-term recurrence for `intFib` on `2 ≤ n`. -/
theorem intFib_rec {n : ℤ} (hn : 2 ≤ n) :
    intFib n = intFib (n - 1) + intFib (n - 2) := by
  by_cases h2 : n = 2
  · subst h2
    decide
  · unfold intFib
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have hk : n.toNat = (n - 2).toNat + 2 := by omega
    have hk1 : (n - 1).toNat = (n - 2).toNat + 1 := by omega
    rw [hk, hk1, Nat.fib_add_two]
    push_cast
    omega

/-- Unrolled three-term recurrence for `intFib` on `3 ≤ n`. -/
theorem intFib_rec3 {n : ℤ} (hn : 3 ≤ n) :
    intFib n = intFib (n - 2) + intFib (n - 2) + intFib (n - 3) := by
  have h1 := intFib_rec (n := n) (by omega)
  have h2 := intFib_rec (n := n - 1) (by omega)
  have hsub1 : n - 1 - 1 = n - 2 := by omega
  have hsub2 : n - 1 - 2 = n - 3 := by omega
  rw [hsub1, hsub2] at h2
  omega

private def intPascal (p : ℤ × ℤ) : ℤ :=
  if p.2 < 1 ∨ p.1 < 1 ∨ p.2 > p.1 then 0
  else (Nat.choose (p.1 - 1).toNat (p.2 - 1).toNat : ℤ)

private theorem intPascal_zero {n m : ℤ} (h : m < 1 ∨ n < 1 ∨ m > n) :
    intPascal (n, m) = 0 := by
  simp [intPascal, h]

private theorem intPascal_one {n m : ℤ} (h0 : ¬ (m < 1 ∨ n < 1 ∨ m > n))
    (h1 : m = 1 ∨ n = 1 ∨ m = n) :
    intPascal (n, m) = 1 := by
  unfold intPascal
  rw [ite_eq_right h0]
  rcases h1 with rfl | rfl | rfl
  · simp
  · have hm : m = 1 := by omega
    subst hm
    simp
  · simp

private theorem intPascal_rec {n m : ℤ}
    (h0 : ¬ (m < 1 ∨ n < 1 ∨ m > n))
    (h1 : ¬ (m = 1 ∨ n = 1 ∨ m = n)) :
    intPascal (n, m) = intPascal (n - 1, m - 1) + intPascal (n - 1, m) := by
  unfold intPascal
  rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hn1 : (n - 1).toNat = (n - 2).toNat + 1 := by omega
  have hm1 : (m - 1).toNat = (m - 2).toNat + 1 := by omega
  have hn2 : (n - 1 - 1).toNat = (n - 2).toNat := by omega
  have hm2 : (m - 1 - 1).toNat = (m - 2).toNat := by omega
  rw [hn1, hm1, hn2, hm2, Nat.choose_succ_succ]
  simp only [Nat.succ_eq_add_one]
  push_cast
  omega

private theorem intPascal_rec3 {n m : ℤ}
    (h0 : ¬ (m < 1 ∨ n < 1 ∨ m > n))
    (h1 : ¬ (m = 1 ∨ n = 1 ∨ m = n)) :
    intPascal (n, m) =
      intPascal (n - 1, m - 1) + intPascal (n - 2, m - 1) + intPascal (n - 2, m) := by
  have hstep := intPascal_rec h0 h1
  by_cases heq : m = n - 1
  · have hleft : intPascal (n - 1, m) = 1 := intPascal_one (by omega) (Or.inr (Or.inr heq))
    have hmid : intPascal (n - 2, m - 1) = 1 :=
      intPascal_one (by omega) (Or.inr (Or.inr (by omega)))
    have hright : intPascal (n - 2, m) = 0 := intPascal_zero (Or.inr (Or.inr (by omega)))
    omega
  · have hsub := intPascal_rec (n := n - 1) (m := m) (by omega) (by omega)
    have h1' : n - 1 - 1 = n - 2 := by omega
    rw [h1'] at hsub
    omega

/-! ### Example 1 (`ex:main`, Fig. `fig:sump`): Synchronized summation -/

section Example1

/-- Function `sum1` from Example 1 (`ex:main`, Fig. `fig:sump`):
`if (n <= 1) return n; return n + sum1(n - 1);`. -/
@[expose]
def sum1 : RecFun ℤ ℤ where
  body n :=
    if n ≤ 1 then pure n
    else (call (n - 1)).bind fun r ↦ pure (n + r)

/-- Function `sum2` from Example 1 (`ex:main`, Fig. `fig:sump`):
`if (n <= 1) return n; res = sum2(n - 1); return res + n;`. -/
@[expose]
def sum2 : RecFun ℤ ℤ where
  body n :=
    if n ≤ 1 then pure n
    else (call (n - 1)).bind fun res ↦ pure (res + n)

/-- `sum1` and `sum2` are in sync (Definition 2, `def:sync`). -/
theorem sum1_sum2_inSync : InSync sum1 sum2 := by
  rw [inSync_iff]
  intro n uf
  rw [callSet_eq_iff]
  intro a
  by_cases h : n ≤ 1
  · simp [sum1, sum2, h]
  · simp [sum1, sum2, h]

/-- `sum1` and `sum2` pass RVT's UF-abstraction check (Fig. `fig:sump:vc`). -/
theorem sum1_sum2_stepEquivUF : StepEquivUF sum1 sum2 := by
  rw [stepEquivUF_iff]
  intro uf n
  by_cases h : n ≤ 1
  · simp [sum1, sum2, h]
  · simp [sum1, sum2, h, add_comm]

/-- Concrete Hoare-rule witness (Eq. (1), `hoare_recursion_sound`): for every `n ≥ 1`, whenever
`sum1(n)` terminates with `y`, `n ≤ y`. -/
theorem sum1_ge_input : SatisfiesSpec (sem sum1) (fun n ↦ 1 ≤ n) (fun n y ↦ n ≤ y) := by
  refine hoare_recursion_sound sum1 (fun n ↦ 1 ≤ n) (fun n y ↦ n ≤ y) ?_
  intro g hspec
  rw [satisfiesSpec_iff] at hspec ⊢
  intro n hn y hy
  rw [stepFun_apply] at hy
  by_cases h1 : n ≤ 1
  · simp only [sum1, ite_eq_left h1, evalBodyPart_pure, Part.mem_some_iff] at hy
    omega
  · simp only [sum1, ite_eq_right h1, evalBodyPart_liftBind, evalBodyPart_pure,
      Part.mem_bind_iff, Part.mem_some_iff] at hy
    rcases hy with ⟨r, hr, hy⟩
    have hrge : n - 1 ≤ r := hspec (n - 1) (by omega) r hr
    omega

/-- Partial equivalence of `sum1` and `sum2` proved via rule `(PART-EQ)` (`partEq_sound`). -/
theorem sum1_sum2_partialEquiv : PartialEquiv sum1 sum2 :=
  partEq_sound sum1_sum2_stepEquivUF

private theorem intSum_mem_evalApprox_sum1 (k : ℕ) :
    ∀ n : ℤ, n ≤ k + 1 → intSum n ∈ evalApprox sum1 (k + 1) n := by
  induction k with
  | zero =>
    intro n hn
    have h1 : n ≤ 1 := by omega
    rw [evalApprox_succ]
    simp [sum1, intSum, h1]
  | succ k ih =>
    intro n hn
    rw [evalApprox_succ]
    by_cases h1 : n ≤ 1
    · simp [sum1, intSum, h1]
    · simp only [sum1, ite_eq_right h1, evalBodyPart_liftBind, evalBodyPart_pure,
        Part.mem_bind_iff, Part.mem_some_iff]
      exact ⟨intSum (n - 1), ih (n - 1) (by omega), intSum_rec h1⟩

private theorem intSum_mem_evalApprox_sum2 (k : ℕ) :
    ∀ n : ℤ, n ≤ k + 1 → intSum n ∈ evalApprox sum2 (k + 1) n := by
  induction k with
  | zero =>
    intro n hn
    have h1 : n ≤ 1 := by omega
    rw [evalApprox_succ]
    simp [sum2, intSum, h1]
  | succ k ih =>
    intro n hn
    rw [evalApprox_succ]
    by_cases h1 : n ≤ 1
    · simp [sum2, intSum, h1]
    · simp only [sum2, ite_eq_right h1, evalBodyPart_liftBind, evalBodyPart_pure,
        Part.mem_bind_iff, Part.mem_some_iff]
      refine ⟨intSum (n - 1), ih (n - 1) (by omega), ?_⟩
      have hrec := intSum_rec h1
      omega

/-- Total semantic equivalence of `sum1` and `sum2` (`sem sum1 = sem sum2`). -/
theorem sum1_sum2_sem_eq : sem sum1 = sem sum2 := by
  refine sem_eq_of_partialEquiv_of_dom sum1_sum2_partialEquiv ?_ ?_
  · intro n
    exact Part.dom_iff_mem.mpr ⟨intSum n,
      (mem_sem_iff_exists_evalApprox sum1 n _).mpr ⟨n.toNat + 1,
        intSum_mem_evalApprox_sum1 n.toNat n (by omega)⟩⟩
  · intro n
    exact Part.dom_iff_mem.mpr ⟨intSum n,
      (mem_sem_iff_exists_evalApprox sum2 n _).mpr ⟨n.toNat + 1,
        intSum_mem_evalApprox_sum2 n.toNat n (by omega)⟩⟩

end Example1

/-! ### Example 2 (`ex:unroll`, Fig. `fig:f1f2`) and Example 4 (`fig:f1f2susetup`) -/

section Example2And4

/-- Function `f1` from Fig. `fig:f1f2` (Fibonacci implementation 1). -/
@[expose]
def fib1 : RecFun ℤ ℤ where
  body n :=
    if n < 1 then pure 0
    else if n ≤ 2 then pure 1
    else (call (n - 1)).bind fun r1 ↦ (call (n - 2)).bind fun r2 ↦ pure (r1 + r2)

/-- Function `f2` from Fig. `fig:f1f2` (Fibonacci implementation 2). -/
@[expose]
def fib2 : RecFun ℤ ℤ where
  body n :=
    if n < 1 then pure 0
    else if n ≤ 2 then pure 1
    else
      (call (n - 2)).bind fun r1 ↦
      (call (n - 2)).bind fun r2 ↦
      (call (n - 3)).bind fun r3 ↦
        pure (r1 + r2 + r3)

/-- The sync-unrolling `su` from Fig. `fig:f1f2cgunrolled` / Fig. `fig:f1f2unrolled`:
unroll `f1(n - 1)` once (call site 0), keep `f1(n - 2)` and all calls in `f2` as leaves. -/
@[expose]
def fibUnroll : UnrollPair where
  left := UnrollPlan.ofList [.once, .stop]
  right := UnrollPlan.rootOnly

@[simp]
theorem fibUnroll_left : fibUnroll.left = UnrollPlan.ofList [.once, .stop] :=
  rfl

@[simp]
theorem fibUnroll_right : fibUnroll.right = UnrollPlan.rootOnly :=
  rfl

theorem fib1_nonNested : NonNested fib1 := by
  rw [nonNested_iff]
  intro n
  by_cases h1 : n < 1
  · simp only [fib1, ite_eq_left h1]
    exact .pure 0 0
  · by_cases h2 : n ≤ 2
    · simp only [fib1, ite_eq_right h1, ite_eq_left h2]
      exact .pure 1 1
    · simp only [fib1, ite_eq_right h1, ite_eq_right h2]
      refine .liftBind (n - 1) _ _ fun _ _ ↦ ?_
      exact .liftBind (n - 2) _ _ fun _ _ ↦ .pure _ _

theorem fib2_nonNested : NonNested fib2 := by
  rw [nonNested_iff]
  intro n
  by_cases h1 : n < 1
  · simp only [fib2, ite_eq_left h1]
    exact .pure 0 0
  · by_cases h2 : n ≤ 2
    · simp only [fib2, ite_eq_right h1, ite_eq_left h2]
      exact .pure 1 1
    · simp only [fib2, ite_eq_right h1, ite_eq_right h2]
      refine .liftBind (n - 2) _ _ fun _ _ ↦ ?_
      refine .liftBind (n - 2) _ _ fun _ _ ↦ ?_
      exact .liftBind (n - 3) _ _ fun _ _ ↦ .pure _ _

/-- Example 2 (`ex:unroll`): `fib1` and `fib2` are not in sync (witness `n = 4`). -/
theorem fib1_fib2_not_inSync : ¬ InSync fib1 fib2 := by
  rw [inSync_iff]
  intro h
  have h4 := h 4 (fun _ ↦ 0)
  have hmem : (3 : ℤ) ∈ callSet (fib1.body 4) (fun _ ↦ 0) := by
    simp [fib1]
  rw [h4] at hmem
  simp [fib2] at hmem

/-- Example 2 (`ex:unroll`): on input `n = 4`, `fib1`'s recursive call with parameter `3` has no
related call in `fib2`. -/
theorem fib1_call_three_no_related (uf : ℤ → ℤ) :
    ¬ ∃ a₂, IsRelatedCall fib1 fib2 uf 4 3 a₂ := by
  rintro ⟨a₂, hrel⟩
  rw [isRelatedCall_iff] at hrel
  rcases hrel with ⟨_, hmem₂, rfl⟩
  simp [fib2] at hmem₂

/-- Step 1 of `GetBaseCasePrecondition` (Fig. `fig:gbc-1`): `ρ₁ = {n | n < 3}`. -/
theorem fib1_naturalBaseCase :
    getNaturalBaseCase fib1 = { n : ℤ | n < 3 } := by
  rw [getNaturalBaseCase_eq_baseInputs]
  ext n
  simp only [mem_baseInputs_iff, isBaseInput_iff, Set.mem_ofPred_eq]
  by_cases h1 : n < 1
  · simp only [fib1, ite_eq_left h1]
    constructor
    · intro _; omega
    · intro _; exact ⟨0, rfl⟩
  · by_cases h2 : n ≤ 2
    · simp only [fib1, ite_eq_right h1, ite_eq_left h2]
      constructor
      · intro _; omega
      · intro _; exact ⟨1, rfl⟩
    · simp only [fib1, ite_eq_right h1, ite_eq_right h2]
      constructor
      · rintro ⟨v, hv⟩
        rw [← Cslib.FreeM.liftBind_eq, ← Cslib.FreeM.pure_eq_pure] at hv
        cases hv
      · omega

/-- Step 1 of `GetBaseCasePrecondition` for `fib2`: `ρ₂ = {n | n < 3}`. -/
theorem fib2_naturalBaseCase :
    getNaturalBaseCase fib2 = { n : ℤ | n < 3 } := by
  rw [getNaturalBaseCase_eq_baseInputs]
  ext n
  simp only [mem_baseInputs_iff, isBaseInput_iff, Set.mem_ofPred_eq]
  by_cases h1 : n < 1
  · simp only [fib2, ite_eq_left h1]
    constructor
    · intro _; omega
    · intro _; exact ⟨0, rfl⟩
  · by_cases h2 : n ≤ 2
    · simp only [fib2, ite_eq_right h1, ite_eq_left h2]
      constructor
      · intro _; omega
      · intro _; exact ⟨1, rfl⟩
    · simp only [fib2, ite_eq_right h1, ite_eq_right h2]
      constructor
      · rintro ⟨v, hv⟩
        rw [← Cslib.FreeM.liftBind_eq, ← Cslib.FreeM.pure_eq_pure] at hv
        cases hv
      · omega

private theorem reachesBase_fib1_left (uf : ℤ → ℤ) (n : ℤ) :
    reachesBase fibUnroll.left fib1 uf n = true ↔ n ≤ 3 := by
  by_cases h1 : n < 1
  · have hb : fib1.body n = pure 0 := by simp [fib1, h1]
    rw [reachesBase_of_pure hb]
    exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  · by_cases h2 : n ≤ 2
    · have hb : fib1.body n = pure 1 := by simp [fib1, h1, h2]
      rw [reachesBase_of_pure hb]
      exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
    · have hb : fib1.body n =
          (Cslib.FreeM.lift (CallF.call (n - 1))).bind
            (fun r1 ↦ (call (n - 2)).bind fun r2 ↦ pure (r1 + r2)) := by
        simp [fib1, h1, h2]
      rw [reachesBase_of_liftBind hb]
      by_cases h3 : n = 3
      · subst h3
        have hb2 : fib1.body 2 = pure 1 := by simp [fib1]
        have hc : reachesBaseChild fib1 uf ChildPlan.once 2 = true := by
          rw [ChildPlan.once_eq_expand, reachesBaseChild_expand_of_pure hb2]
        simp [hc]
      · have h1' : ¬ n - 1 < 1 := by omega
        have h2' : ¬ n - 1 ≤ 2 := by omega
        have hb' : fib1.body (n - 1) =
            (Cslib.FreeM.lift (CallF.call (n - 1 - 1))).bind
              (fun r1 ↦ (call (n - 1 - 2)).bind fun r2 ↦ pure (r1 + r2)) := by
          simp [fib1, h1', h2']
        have hc : reachesBaseChild fib1 uf ChildPlan.once (n - 1) = false := by
          rw [ChildPlan.once_eq_expand, reachesBaseChild_expand_of_liftBind hb']
          simp
        simp [hc]
        omega

private theorem reachesBase_fib2_right (uf : ℤ → ℤ) (n : ℤ) :
    reachesBase fibUnroll.right fib2 uf n = true ↔ n ≤ 2 := by
  rw [fibUnroll_right, reachesBase_rootOnly_iff]
  have h := Set.ext_iff.mp fib2_naturalBaseCase n
  rw [getNaturalBaseCase_eq_baseInputs, mem_baseInputs_iff] at h
  simp only [Set.mem_ofPred_eq] at h
  rw [h]
  constructor <;> omega

/-- Step 2 of `GetBaseCasePrecondition` (Fig. `fig:f1f2bc`): `bcpc₁ = {n | n ≤ 3}`. -/
theorem fib1_bcpc :
    getBaseCasePrecondition fib1 fibUnroll.left 0 = { n : ℤ | n ≤ 3 } := by
  ext n
  exact reachesBase_fib1_left (fun _ ↦ 0) n

/-- Step 2 of `GetBaseCasePrecondition` for `fib2`: `bcpc₂ = {n | n ≤ 2}`. -/
theorem fib2_bcpc :
    getBaseCasePrecondition fib2 fibUnroll.right 0 = { n : ℤ | n ≤ 2 } := by
  ext n
  exact reachesBase_fib2_right (fun _ ↦ 0) n

/-- Base-case domain of `(fib1, fib2)` under `fibUnroll` is `{n | n ≤ 3}`. -/
theorem fib_baseCaseDomain :
    baseCaseDomain fib1 fib2 fibUnroll = { n : ℤ | n ≤ 3 } := by
  rw [baseCaseDomain_eq_getBaseCasePrecondition fib1_nonNested fib2_nonNested fibUnroll 0,
    fib1_bcpc, fib2_bcpc]
  ext n
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  omega

/-- Step-case domain of `(fib1, fib2)` under `fibUnroll` is `{n | 4 ≤ n}`. -/
theorem fib_stepCaseDomain :
    stepCaseDomain fib1 fib2 fibUnroll = { n : ℤ | 4 ≤ n } := by
  ext n
  rw [mem_stepCaseDomain_iff, fib_baseCaseDomain]
  simp only [Set.mem_ofPred_eq]
  omega

private theorem fib1_unroll_callList {n : ℤ} (hn : 4 ≤ n) (uf : ℤ → ℤ) :
    callList (unrollBody fibUnroll.left fib1 n) uf = [n - 2, n - 3, n - 2] := by
  have h1 : ¬ n < 1 := by omega
  have h2 : ¬ n ≤ 2 := by omega
  have h3 : ¬ n - 1 < 1 := by omega
  have h4 : ¬ n - 1 ≤ 2 := by omega
  have hs1 : n - 1 - 1 = n - 2 := by omega
  have hs2 : n - 1 - 2 = n - 3 := by omega
  rw [unrollBody_apply]
  simp [fibUnroll_left, fib1, h1, h2, h3, h4, hs1, hs2]

private theorem fib2_unroll_callList {n : ℤ} (hn : 4 ≤ n) (uf : ℤ → ℤ) :
    callList (unrollBody fibUnroll.right fib2 n) uf = [n - 2, n - 2, n - 3] := by
  have h1 : ¬ n < 1 := by omega
  have h2 : ¬ n ≤ 2 := by omega
  simp [fibUnroll, fib2, h1, h2]

private theorem fib1_shiftEquivariant :
    ShiftEquivariantOn fib1 fibUnroll.left { n : ℤ | 4 ≤ n } ({(-2 : ℤ), (-3 : ℤ)}) := by
  rw [shiftEquivariantOn_iff]
  intro n hn uf
  ext a
  simp only [mem_callSet_iff, fib1_unroll_callList hn uf, List.mem_cons, List.not_mem_nil,
    or_false, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨-2, Or.inl rfl, by omega⟩
    · exact ⟨-3, Or.inr rfl, by omega⟩
    · exact ⟨-2, Or.inl rfl, by omega⟩
  · rintro ⟨δ, rfl | rfl, rfl⟩
    · left; omega
    · right; left; omega

private theorem fib2_shiftEquivariant :
    ShiftEquivariantOn fib2 fibUnroll.right { n : ℤ | 4 ≤ n } ({(-2 : ℤ), (-3 : ℤ)}) := by
  rw [shiftEquivariantOn_iff]
  intro n hn uf
  ext a
  simp only [mem_callSet_iff, fib2_unroll_callList hn uf, List.mem_cons, List.not_mem_nil,
    or_false, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨-2, Or.inl rfl, by omega⟩
    · exact ⟨-2, Or.inl rfl, by omega⟩
    · exact ⟨-3, Or.inr rfl, by omega⟩
  · rintro ⟨δ, rfl | rfl, rfl⟩
    · left; omega
    · right; right; omega

/-- Example 4 (`fig:f1f2susetup`, Algorithm 3): for every `n ≥ 6`, `(n, fibUnroll)` is a valid
counterexample witness of `FindSyncUnrolling` at unwinding bound `uw = 1`. -/
theorem fib_findSyncUnrolling_witness (n : ℤ) (hn : 6 ≤ n) (uf : ℤ → ℤ) :
    FindSyncUnrollingWitness fib1 fib2 1 n fibUnroll uf where
  depth_left := by
    rw [UnrollPlan.hasDepthLe_iff]
    intro i
    cases i with
    | zero =>
      change ChildPlan.HasDepthLe 1 ChildPlan.once
      rw [ChildPlan.once_eq_expand, ChildPlan.hasDepthLe_expand_succ_iff]
      intro _
      exact ChildPlan.hasDepthLe_stop 0
    | succ i =>
      cases i with
      | zero => exact ChildPlan.hasDepthLe_stop 1
      | succ _ => exact ChildPlan.hasDepthLe_stop 1
  depth_right := UnrollPlan.hasDepthLe_rootOnly 1
  no_base_left := by
    have h := (reachesBase_fib1_left uf n).not.mpr (by omega)
    exact Bool.eq_false_iff.mpr h
  no_base_right := by
    have h := (reachesBase_fib2_right uf n).not.mpr (by omega)
    exact Bool.eq_false_iff.mpr h
  leaves_nonbase_left := by
    intro a ha
    rw [mem_callSet_iff, fib1_unroll_callList (by omega) uf] at ha
    have hbase := congrFun (congrArg Membership.mem fib1_naturalBaseCase) a
    rw [getNaturalBaseCase_eq_baseInputs] at hbase
    have ha' : a = n - 2 ∨ a = n - 3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      tauto
    intro hba
    have hlt : a < 3 := by
      have : a ∈ baseInputs fib1 := hba
      simpa only [Set.mem_ofPred_eq] using hbase.mp this
    omega
  leaves_nonbase_right := by
    intro a ha
    rw [mem_callSet_iff, fib2_unroll_callList (by omega) uf] at ha
    have hbase := congrFun (congrArg Membership.mem fib2_naturalBaseCase) a
    rw [getNaturalBaseCase_eq_baseInputs] at hbase
    have ha' : a = n - 2 ∨ a = n - 3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      tauto
    intro hba
    have hlt : a < 3 := by
      have : a ∈ baseInputs fib2 := hba
      simpa only [Set.mem_ofPred_eq] using hbase.mp this
    omega
  size_left := by
    rw [fib1_unroll_callList (by omega) uf]
    simp
  size_right := by
    rw [fib2_unroll_callList (by omega) uf]
    simp
  leaves_eq := by
    have hn4 : 4 ≤ n := by omega
    ext a
    simp only [mem_callSet_iff, fib1_unroll_callList hn4 uf, fib2_unroll_callList hn4 uf,
      List.mem_cons, List.not_mem_nil, or_false]
    tauto

/-- Formalization note on Example 4 (`fig:f1f2susetup`, `main.tex:716`): because `assume(n > 2)`
is placed at the entry of `f1` and `f2` in Fig. `fig:f1f2susetup`, any input `n ≤ 5` (including
`n = 3, 4, 5`) either reaches a base case or produces the leaf `n - 3 ≤ 2`, which violates
`assume(n > 2)`. Thus `FindSyncUnrollingWitness` fails for all `n ≤ 5` (exact threshold `6 ≤ n`). -/
theorem fib_findSyncUnrolling_blocked_le_five (n : ℤ) (hn : n ≤ 5) (uf : ℤ → ℤ) :
    ¬ FindSyncUnrollingWitness fib1 fib2 1 n fibUnroll uf := by
  intro hw
  by_cases h4 : 4 ≤ n
  · have hmem : n - 3 ∈ callSet (unrollBody fibUnroll.left fib1 n) uf := by
      rw [mem_callSet_iff, fib1_unroll_callList h4 uf]
      simp
    have hnb := hw.leaves_nonbase_left (n - 3) hmem
    have hbase := congrFun (congrArg Membership.mem fib1_naturalBaseCase) (n - 3)
    rw [getNaturalBaseCase_eq_baseInputs] at hbase
    apply hnb
    have hlt : n - 3 < 3 := by omega
    exact hbase.mpr hlt
  · have htrue : reachesBase fibUnroll.left fib1 uf n = true :=
      (reachesBase_fib1_left uf n).mpr (by omega)
    rw [hw.no_base_left] at htrue
    cases htrue

/-- Example 2 (`ex:unroll`, Definition 3): `fibUnroll` is a global `Sync-Unrolling` of
`(fib1, fib2)`, lifted from the single Algorithm 3 witness `x₀ = 6` via shift equivariance. -/
theorem fib1_fib2_isSyncUnrolling : IsSyncUnrolling fib1 fib2 fibUnroll := by
  rw [isSyncUnrolling_iff, fib_stepCaseDomain]
  exact findSyncUnrolling_global_sync_of_shiftEquivariant
    fib1_shiftEquivariant fib2_shiftEquivariant (x₀ := 6) (by decide)
    (uf₀ := fun _ ↦ 0) (fib_findSyncUnrolling_witness 6 (by decide) (fun _ ↦ 0)).leaves_eq

/-- Section 3 (L344): on input `n = 3` (inside the base-case domain), `fib1^{su}` reaches a base
case in `f1_(2)` leaving leaf call `{1}`, whereas `fib2^{su}` has leaf calls `{1, 0}`. -/
theorem fib1_fib2_unroll_not_inSync_at_three (uf : ℤ → ℤ) :
    callSet (unrollBody fibUnroll.left fib1 3) uf ≠
      callSet (unrollBody fibUnroll.right fib2 3) uf := by
  intro heq
  have h0 : (0 : ℤ) ∈ callSet (unrollBody fibUnroll.right fib2 3) uf := by
    simp [fibUnroll_right, fib2]
  rw [← heq, unrollBody_apply] at h0
  simp [fibUnroll_left, fib1] at h0

private theorem intFib_mem_evalApprox_fib1 (k : ℕ) :
    ∀ n : ℤ, n ≤ k + 2 → intFib n ∈ evalApprox fib1 (k + 1) n := by
  induction k with
  | zero =>
    intro n hn
    rw [evalApprox_succ]
    by_cases h1 : n < 1
    · simp [fib1, h1, intFib_of_lt_one h1]
    · have h2 : n ≤ 2 := by omega
      simp only [fib1, ite_eq_right h1, ite_eq_left h2, evalBodyPart_pure, Part.mem_some_iff]
      have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl
      · exact intFib_one
      · exact intFib_two
  | succ k ih =>
    intro n hn
    rw [evalApprox_succ]
    by_cases h1 : n < 1
    · simp [fib1, h1, intFib_of_lt_one h1]
    · by_cases h2 : n ≤ 2
      · simp only [fib1, ite_eq_right h1, ite_eq_left h2, evalBodyPart_pure, Part.mem_some_iff]
        have : n = 1 ∨ n = 2 := by omega
        rcases this with rfl | rfl
        · exact intFib_one
        · exact intFib_two
      · simp only [fib1, ite_eq_right h1, ite_eq_right h2, evalBodyPart_liftBind,
          evalBodyPart_pure, Part.mem_bind_iff, Part.mem_some_iff]
        exact ⟨intFib (n - 1), ih (n - 1) (by omega), intFib (n - 2), ih (n - 2) (by omega),
          intFib_rec (by omega)⟩

private theorem intFib_mem_evalApprox_fib2 (k : ℕ) :
    ∀ n : ℤ, n ≤ k + 2 → intFib n ∈ evalApprox fib2 (k + 1) n := by
  induction k with
  | zero =>
    intro n hn
    rw [evalApprox_succ]
    by_cases h1 : n < 1
    · simp [fib2, h1, intFib_of_lt_one h1]
    · have h2 : n ≤ 2 := by omega
      simp only [fib2, ite_eq_right h1, ite_eq_left h2, evalBodyPart_pure, Part.mem_some_iff]
      have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl
      · exact intFib_one
      · exact intFib_two
  | succ k ih =>
    intro n hn
    rw [evalApprox_succ]
    by_cases h1 : n < 1
    · simp [fib2, h1, intFib_of_lt_one h1]
    · by_cases h2 : n ≤ 2
      · simp only [fib2, ite_eq_right h1, ite_eq_left h2, evalBodyPart_pure, Part.mem_some_iff]
        have : n = 1 ∨ n = 2 := by omega
        rcases this with rfl | rfl
        · exact intFib_one
        · exact intFib_two
      · simp only [fib2, ite_eq_right h1, ite_eq_right h2, evalBodyPart_liftBind,
          evalBodyPart_pure, Part.mem_bind_iff, Part.mem_some_iff]
        exact ⟨intFib (n - 2), ih (n - 2) (by omega), intFib (n - 2), ih (n - 2) (by omega),
          intFib (n - 3), ih (n - 3) (by omega), intFib_rec3 (by omega)⟩

/-- Depth-bounded symbolic execution (depth `d = 2`) discharges `(PATH-BASE-EQUIV)` for
`(fib1, fib2)` on `{n | n ≤ 3}`. -/
theorem fib1_fib2_depthBoundedSymExec :
    DepthBoundedSymExec fib1 fib2 (baseCaseDomain fib1 fib2 fibUnroll) 2 := by
  rw [depthBoundedSymExec_iff, fib_baseCaseDomain]
  refine ⟨?_, ?_, ?_⟩
  · intro n hn _
    exact Part.dom_iff_mem.mpr ⟨intFib n, intFib_mem_evalApprox_fib1 1 n hn⟩
  · intro n hn _
    exact Part.dom_iff_mem.mpr ⟨intFib n, intFib_mem_evalApprox_fib2 1 n hn⟩
  · intro n hn y₁ y₂ hy₁ hy₂
    have h1 := Part.mem_unique hy₁ (intFib_mem_evalApprox_fib1 1 n hn)
    have h2 := Part.mem_unique hy₂ (intFib_mem_evalApprox_fib2 1 n hn)
    rw [h1, h2]

/-- `(PATH-STEP-EQUIV)` holds for `(fib1, fib2)` under `fibUnroll` on `{n | 4 ≤ n}`. -/
theorem fib1_fib2_pathStepEquiv :
    PathStepEquiv fib1 fib2 fibUnroll (baseCaseDomain fib1 fib2 fibUnroll) := by
  rw [pathStepEquiv_iff]
  change ∀ x ∈ stepCaseDomain fib1 fib2 fibUnroll, _
  rw [fib_stepCaseDomain]
  intro n hn uf
  have hn4 : 4 ≤ n := hn
  have h1 : ¬ n < 1 := by omega
  have h2 : ¬ n ≤ 2 := by omega
  have h3 : ¬ n - 1 < 1 := by omega
  have h4 : ¬ n - 1 ≤ 2 := by omega
  have hs1 : n - 1 - 1 = n - 2 := by omega
  have hs2 : n - 1 - 2 = n - 3 := by omega
  rw [unrollBody_apply, fibUnroll_left, fibUnroll_right, unrollBody_rootOnly]
  simp [fib1, fib2, h1, h2, h3, h4, hs1, hs2]
  omega

/-- Partial equivalence of `fib1` and `fib2` proved directly via Proposition 1
(`pathPartEq_sound_baseCaseDomain`) and `depthBoundedSymExec_sound`. -/
theorem fib1_fib2_partialEquiv : PartialEquiv fib1 fib2 :=
  pathPartEq_sound_baseCaseDomain
    (depthBoundedSymExec_sound fib1_fib2_depthBoundedSymExec)
    fib1_fib2_pathStepEquiv

/-- Concrete Proposition 2 (`pathPremises_sound`) witness for `(fib1, fib2)` using an explicit
symbolic-execution path cover on `baseCaseDomain fib1 fib2 fibUnroll = {n | n ≤ 3}`. -/
theorem fib1_fib2_partialEquiv_via_pathPremises : PartialEquiv fib1 fib2 := by
  let p0 : SymExecPath ℤ ℤ := ⟨{ n | n < 1 }, fun _ ↦ 0, fun _ ↦ 0⟩
  let p1 : SymExecPath ℤ ℤ := ⟨{ n | 1 ≤ n ∧ n ≤ 2 }, fun _ ↦ 1, fun _ ↦ 1⟩
  let p3 : SymExecPath ℤ ℤ := ⟨{ n | n = 3 }, fun _ ↦ 2, fun _ ↦ 2⟩
  refine pathPremises_sound (su := fibUnroll) (B := baseCaseDomain fib1 fib2 fibUnroll)
    (paths := ({p0, p1, p3} : Set (SymExecPath ℤ ℤ))) ?_ ?_ fib1_fib2_pathStepEquiv
  · rw [symExecCover_iff, fib_baseCaseDomain]
    intro n hn y₁ y₂ h₁ h₂
    have hnle : n ≤ 3 := hn
    have hf₁ : intFib n ∈ sem fib1 n :=
      (mem_sem_iff_exists_evalApprox fib1 n _).mpr ⟨2, intFib_mem_evalApprox_fib1 1 n hnle⟩
    have hf₂ : intFib n ∈ sem fib2 n :=
      (mem_sem_iff_exists_evalApprox fib2 n _).mpr ⟨2, intFib_mem_evalApprox_fib2 1 n hnle⟩
    have hy₁ : y₁ = intFib n := Part.mem_unique h₁ hf₁
    have hy₂ : y₂ = intFib n := Part.mem_unique h₂ hf₂
    by_cases hlt : n < 1
    · refine ⟨p0, Set.mem_insert _ _, hlt, ?_, ?_⟩
      · rw [hy₁, intFib_of_lt_one hlt]
      · rw [hy₂, intFib_of_lt_one hlt]
    · by_cases hle : n ≤ 2
      · have hval : intFib n = 1 := by
          have : n = 1 ∨ n = 2 := by omega
          rcases this with rfl | rfl
          · exact intFib_one
          · exact intFib_two
        refine ⟨p1, Set.mem_insert_of_mem _ (Set.mem_insert _ _), ⟨by omega, hle⟩, ?_, ?_⟩
        · rw [hy₁, hval]
        · rw [hy₂, hval]
      · have hn3 : n = 3 := by omega
        have hval : intFib 3 = 2 := by decide
        refine ⟨p3, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl), hn3, ?_, ?_⟩
        · rw [hy₁, hn3, hval]
        · rw [hy₂, hn3, hval]
  · intro p hp x _
    rcases hp with rfl | rfl | rfl <;> rfl

/-- Total semantic equivalence of `fib1` and `fib2` (`sem fib1 = sem fib2`). -/
theorem fib1_fib2_sem_eq : sem fib1 = sem fib2 := by
  refine sem_eq_of_partialEquiv_of_dom fib1_fib2_partialEquiv ?_ ?_
  · intro n
    exact Part.dom_iff_mem.mpr ⟨intFib n,
      (mem_sem_iff_exists_evalApprox fib1 n _).mpr ⟨n.toNat + 1,
        intFib_mem_evalApprox_fib1 n.toNat n (by omega)⟩⟩
  · intro n
    exact Part.dom_iff_mem.mpr ⟨intFib n,
      (mem_sem_iff_exists_evalApprox fib2 n _).mpr ⟨n.toNat + 1,
        intFib_mem_evalApprox_fib2 n.toNat n (by omega)⟩⟩

end Example2And4

/-! ### Example 3 (`fig:pascal`): Pascal's triangle and unbounded base-case depth -/

section Example3

/-- Function `p1` from Fig. `fig:pascal` (Pascal's triangle implementation 1). -/
@[expose]
def pascal1 : RecFun (ℤ × ℤ) ℤ where
  body p :=
    if p.2 < 1 ∨ p.1 < 1 ∨ p.2 > p.1 then pure 0
    else if p.2 = 1 ∨ p.1 = 1 ∨ p.2 = p.1 then pure 1
    else
      (call (p.1 - 1, p.2 - 1)).bind fun r1 ↦
      (call (p.1 - 1, p.2)).bind fun r2 ↦
        pure (r1 + r2)

/-- Function `p2` from Fig. `fig:pascal` (Pascal's triangle implementation 2). -/
@[expose]
def pascal2 : RecFun (ℤ × ℤ) ℤ where
  body p :=
    if p.2 < 1 ∨ p.1 < 1 ∨ p.2 > p.1 then pure 0
    else if p.2 = 1 ∨ p.1 = 1 ∨ p.2 = p.1 then pure 1
    else
      (call (p.1 - 1, p.2 - 1)).bind fun r1 ↦
      (call (p.1 - 2, p.2 - 1)).bind fun r2 ↦
      (call (p.1 - 2, p.2)).bind fun r3 ↦
        pure (r1 + r2 + r3)

/-- Sync-unrolling for `(pascal1, pascal2)`: unroll the second call `p1(n - 1, m)` once. -/
@[expose]
def pascalUnroll : UnrollPair where
  left := UnrollPlan.ofList [.stop, .once]
  right := UnrollPlan.rootOnly

theorem pascal1_nonNested : NonNested pascal1 := by
  rw [nonNested_iff]
  intro ⟨n, m⟩
  by_cases h0 : m < 1 ∨ n < 1 ∨ m > n
  · simp only [pascal1, ite_eq_left h0]
    exact .pure 0 0
  · by_cases h1 : m = 1 ∨ n = 1 ∨ m = n
    · simp only [pascal1, ite_eq_right h0, ite_eq_left h1]
      exact .pure 1 1
    · simp only [pascal1, ite_eq_right h0, ite_eq_right h1]
      refine .liftBind (n - 1, m - 1) _ _ fun _ _ ↦ ?_
      exact .liftBind (n - 1, m) _ _ fun _ _ ↦ .pure _ _

theorem pascal2_nonNested : NonNested pascal2 := by
  rw [nonNested_iff]
  intro ⟨n, m⟩
  by_cases h0 : m < 1 ∨ n < 1 ∨ m > n
  · simp only [pascal2, ite_eq_left h0]
    exact .pure 0 0
  · by_cases h1 : m = 1 ∨ n = 1 ∨ m = n
    · simp only [pascal2, ite_eq_right h0, ite_eq_left h1]
      exact .pure 1 1
    · simp only [pascal2, ite_eq_right h0, ite_eq_right h1]
      refine .liftBind (n - 1, m - 1) _ _ fun _ _ ↦ ?_
      refine .liftBind (n - 2, m - 1) _ _ fun _ _ ↦ ?_
      exact .liftBind (n - 2, m) _ _ fun _ _ ↦ .pure _ _

private theorem reachesBase_pascal1_left (uf : ℤ × ℤ → ℤ) (n m : ℤ) :
    reachesBase pascalUnroll.left pascal1 uf (n, m) = true ↔ ¬ (2 ≤ m ∧ m + 2 ≤ n) := by
  by_cases h0 : m < 1 ∨ n < 1 ∨ m > n
  · have hb : pascal1.body (n, m) = pure 0 := by simp [pascal1, h0]
    rw [reachesBase_of_pure hb]
    exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  · by_cases h1 : m = 1 ∨ n = 1 ∨ m = n
    · have hb : pascal1.body (n, m) = pure 1 := by simp [pascal1, h0, h1]
      rw [reachesBase_of_pure hb]
      exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
    · have hb : pascal1.body (n, m) =
          (Cslib.FreeM.lift (CallF.call (n - 1, m - 1))).bind
            (fun r1 ↦ (call (n - 1, m)).bind fun r2 ↦ pure (r1 + r2)) := by
        simp [pascal1, h0, h1]
      rw [reachesBase_of_liftBind hb]
      have h0child : pascalUnroll.left.child 0 = .stop := rfl
      have h1child : pascalUnroll.left.child 1 = ChildPlan.once := rfl
      by_cases h2 : m = n - 1
      · have hs0 : ¬ (m < 1 ∨ n - 1 < 1 ∨ m > n - 1) := by omega
        have hs1 : m = 1 ∨ n - 1 = 1 ∨ m = n - 1 := Or.inr (Or.inr h2)
        have hb' : pascal1.body (n - 1, m) = pure 1 := by simp [pascal1, hs0, hs1]
        have hc : reachesBaseChild pascal1 uf ChildPlan.once (n - 1, m) = true :=
          reachesBaseChild_expand_of_pure hb'
        simp [h0child, h1child, hc]
        omega
      · have hs0 : ¬ (m < 1 ∨ n - 1 < 1 ∨ m > n - 1) := by omega
        have hs1 : ¬ (m = 1 ∨ n - 1 = 1 ∨ m = n - 1) := by omega
        have hb' : pascal1.body (n - 1, m) =
            (Cslib.FreeM.lift (CallF.call (n - 1 - 1, m - 1))).bind
              (fun r1 ↦ (call (n - 1 - 1, m)).bind fun r2 ↦ pure (r1 + r2)) := by
          simp [pascal1, hs0, hs1]
        have hc : reachesBaseChild pascal1 uf ChildPlan.once (n - 1, m) = false := by
          rw [ChildPlan.once_eq_expand, reachesBaseChild_expand_of_liftBind hb']
          simp
        simp [h0child, h1child, hc]
        omega

private theorem reachesBase_pascal2_right (uf : ℤ × ℤ → ℤ) (n m : ℤ) :
    reachesBase pascalUnroll.right pascal2 uf (n, m) = true ↔ ¬ (2 ≤ m ∧ m + 1 ≤ n) := by
  by_cases h0 : m < 1 ∨ n < 1 ∨ m > n
  · have hb : pascal2.body (n, m) = pure 0 := by simp [pascal2, h0]
    rw [reachesBase_of_pure hb]
    exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  · by_cases h1 : m = 1 ∨ n = 1 ∨ m = n
    · have hb : pascal2.body (n, m) = pure 1 := by simp [pascal2, h0, h1]
      rw [reachesBase_of_pure hb]
      exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
    · rw [pascalUnroll, reachesBase_rootOnly_iff]
      constructor
      · rintro ⟨v, hv⟩
        simp only [pascal2, ite_eq_right h0, ite_eq_right h1] at hv
        rw [← Cslib.FreeM.liftBind_eq, ← Cslib.FreeM.pure_eq_pure] at hv
        cases hv
      · omega

/-- Exact step-case domain of `(pascal1, pascal2)` under `pascalUnroll`: `2 ≤ m ∧ m + 2 ≤ n`. -/
theorem pascal_stepCaseDomain :
    stepCaseDomain pascal1 pascal2 pascalUnroll = { p : ℤ × ℤ | 2 ≤ p.2 ∧ p.2 + 2 ≤ p.1 } := by
  ext ⟨n, m⟩
  simp only [mem_stepCaseDomain_iff,
    baseCaseDomain_eq_getBaseCasePrecondition pascal1_nonNested pascal2_nonNested pascalUnroll 0,
    Set.mem_union, mem_getBaseCasePrecondition_iff, Set.mem_ofPred_eq,
    reachesBase_pascal1_left, reachesBase_pascal2_right]
  omega

/-- `pascalUnroll` is a `Sync-Unrolling` of `pascal1` and `pascal2`. -/
theorem pascal1_pascal2_isSyncUnrolling :
    IsSyncUnrolling pascal1 pascal2 pascalUnroll := by
  rw [isSyncUnrolling_iff, isSyncUnrollingOn_iff, pascal_stepCaseDomain]
  rintro ⟨n, m⟩ ⟨hm, hmn⟩ uf
  have h0 : ¬ (m < 1 ∨ n < 1 ∨ m > n) := by omega
  have h1 : ¬ (m = 1 ∨ n = 1 ∨ m = n) := by omega
  have hs0 : ¬ (m < 1 ∨ n - 1 < 1 ∨ m > n - 1) := by omega
  have hs1 : ¬ (m = 1 ∨ n - 1 = 1 ∨ m = n - 1) := by omega
  have hn2 : n - 1 - 1 = n - 2 := by omega
  rw [callSet_eq_iff, unrollBody_apply]
  intro a
  simp [pascalUnroll, pascal1, pascal2, h0, h1, hs0, hs1, hn2]

private theorem intPascal_mem_evalApprox_pascal1 (k : ℕ) :
    ∀ p : ℤ × ℤ, p.1 ≤ k + 1 → intPascal p ∈ evalApprox pascal1 (k + 1) p := by
  induction k with
  | zero =>
    rintro ⟨n, m⟩ hn
    rw [evalApprox_succ]
    by_cases h0 : m < 1 ∨ n < 1 ∨ m > n
    · simp [pascal1, h0, intPascal_zero h0]
    · have h1 : m = 1 ∨ n = 1 ∨ m = n := by omega
      simp [pascal1, h0, h1, intPascal_one h0 h1]
  | succ k ih =>
    rintro ⟨n, m⟩ hn
    rw [evalApprox_succ]
    by_cases h0 : m < 1 ∨ n < 1 ∨ m > n
    · simp [pascal1, h0, intPascal_zero h0]
    · by_cases h1 : m = 1 ∨ n = 1 ∨ m = n
      · simp [pascal1, h0, h1, intPascal_one h0 h1]
      · simp only [pascal1, ite_eq_right h0, ite_eq_right h1, evalBodyPart_liftBind,
          evalBodyPart_pure, Part.mem_bind_iff, Part.mem_some_iff]
        exact ⟨intPascal (n - 1, m - 1), ih (n - 1, m - 1) (by omega),
          intPascal (n - 1, m), ih (n - 1, m) (by omega), intPascal_rec h0 h1⟩

private theorem intPascal_mem_evalApprox_pascal2 (k : ℕ) :
    ∀ p : ℤ × ℤ, p.1 ≤ k + 1 → intPascal p ∈ evalApprox pascal2 (k + 1) p := by
  induction k with
  | zero =>
    rintro ⟨n, m⟩ hn
    rw [evalApprox_succ]
    by_cases h0 : m < 1 ∨ n < 1 ∨ m > n
    · simp [pascal2, h0, intPascal_zero h0]
    · have h1 : m = 1 ∨ n = 1 ∨ m = n := by omega
      simp [pascal2, h0, h1, intPascal_one h0 h1]
  | succ k ih =>
    rintro ⟨n, m⟩ hn
    rw [evalApprox_succ]
    by_cases h0 : m < 1 ∨ n < 1 ∨ m > n
    · simp [pascal2, h0, intPascal_zero h0]
    · by_cases h1 : m = 1 ∨ n = 1 ∨ m = n
      · simp [pascal2, h0, h1, intPascal_one h0 h1]
      · simp only [pascal2, ite_eq_right h0, ite_eq_right h1, evalBodyPart_liftBind,
          evalBodyPart_pure, Part.mem_bind_iff, Part.mem_some_iff]
        exact ⟨intPascal (n - 1, m - 1), ih (n - 1, m - 1) (by omega),
          intPascal (n - 2, m - 1), ih (n - 2, m - 1) (by omega),
          intPascal (n - 2, m), ih (n - 2, m) (by omega), intPascal_rec3 h0 h1⟩

/-- Partial equivalence of `pascal1` and `pascal2` proved via Proposition 1
(`pathPartEq_sound_baseCaseDomain`). -/
theorem pascal1_pascal2_partialEquiv : PartialEquiv pascal1 pascal2 := by
  refine pathPartEq_sound_baseCaseDomain (su := pascalUnroll) ?_ ?_
  · rw [pathBaseEquiv_iff, partialEquivOn_iff]
    rintro ⟨n, m⟩ _ y₁ y₂ h₁ h₂
    rw [sem_unroll] at h₁ h₂
    have hp₁ : intPascal (n, m) ∈ sem pascal1 (n, m) :=
      (mem_sem_iff_exists_evalApprox pascal1 (n, m) _).mpr
        ⟨n.toNat + 1, intPascal_mem_evalApprox_pascal1 n.toNat (n, m) (by omega)⟩
    have hp₂ : intPascal (n, m) ∈ sem pascal2 (n, m) :=
      (mem_sem_iff_exists_evalApprox pascal2 (n, m) _).mpr
        ⟨n.toNat + 1, intPascal_mem_evalApprox_pascal2 n.toNat (n, m) (by omega)⟩
    rw [Part.mem_unique h₁ hp₁, Part.mem_unique h₂ hp₂]
  · rw [pathStepEquiv_iff]
    change ∀ x ∈ stepCaseDomain pascal1 pascal2 pascalUnroll, _
    rw [pascal_stepCaseDomain]
    rintro ⟨n, m⟩ ⟨hm, hmn⟩ uf
    have h0 : ¬ (m < 1 ∨ n < 1 ∨ m > n) := by omega
    have h1 : ¬ (m = 1 ∨ n = 1 ∨ m = n) := by omega
    have hs0 : ¬ (m < 1 ∨ n - 1 < 1 ∨ m > n - 1) := by omega
    have hs1 : ¬ (m = 1 ∨ n - 1 = 1 ∨ m = n - 1) := by omega
    have hn2 : n - 1 - 1 = n - 2 := by omega
    rw [unrollBody_apply]
    simp [pascalUnroll, pascal1, pascal2, h0, h1, hs0, hs1, hn2]
    omega

/-- Total semantic equivalence of `pascal1` and `pascal2` (`sem pascal1 = sem pascal2`). -/
theorem pascal1_pascal2_sem_eq : sem pascal1 = sem pascal2 := by
  refine sem_eq_of_partialEquiv_of_dom pascal1_pascal2_partialEquiv ?_ ?_
  · rintro ⟨n, m⟩
    exact Part.dom_iff_mem.mpr ⟨intPascal (n, m),
      (mem_sem_iff_exists_evalApprox pascal1 (n, m) _).mpr
        ⟨n.toNat + 1, intPascal_mem_evalApprox_pascal1 n.toNat (n, m) (by omega)⟩⟩
  · rintro ⟨n, m⟩
    exact Part.dom_iff_mem.mpr ⟨intPascal (n, m),
      (mem_sem_iff_exists_evalApprox pascal2 (n, m) _).mpr
        ⟨n.toNat + 1, intPascal_mem_evalApprox_pascal2 n.toNat (n, m) (by omega)⟩⟩

private theorem pascal1_not_dom_diag (k : ℕ) :
    ∀ j : ℕ, k ≤ j → ¬ (evalApprox pascal1 (k + 1) ((j : ℤ) + 3, (j : ℤ) + 2)).Dom := by
  induction k with
  | zero =>
    intro j _ hdom
    rw [evalApprox_succ] at hdom
    have h0 : ¬ ((j : ℤ) + 2 < 1 ∨ (j : ℤ) + 3 < 1 ∨ (j : ℤ) + 2 > (j : ℤ) + 3) := by omega
    have h1 : ¬ ((j : ℤ) + 2 = 1 ∨ (j : ℤ) + 3 = 1 ∨ (j : ℤ) + 2 = (j : ℤ) + 3) := by omega
    simp only [pascal1, ite_eq_right h0, ite_eq_right h1, evalBodyPart_liftBind, evalApprox_zero,
      Part.bind_none, Part.not_none_dom] at hdom
  | succ k ih =>
    intro j hj hdom
    cases j with
    | zero => omega
    | succ j' =>
      rw [evalApprox_succ] at hdom
      have h0 : ¬ (((j' + 1 : ℕ) : ℤ) + 2 < 1 ∨ ((j' + 1 : ℕ) : ℤ) + 3 < 1 ∨
          ((j' + 1 : ℕ) : ℤ) + 2 > ((j' + 1 : ℕ) : ℤ) + 3) := by omega
      have h1 : ¬ (((j' + 1 : ℕ) : ℤ) + 2 = 1 ∨ ((j' + 1 : ℕ) : ℤ) + 3 = 1 ∨
          ((j' + 1 : ℕ) : ℤ) + 2 = ((j' + 1 : ℕ) : ℤ) + 3) := by omega
      simp only [pascal1, ite_eq_right h0, ite_eq_right h1, evalBodyPart_liftBind,
        Part.bind_dom] at hdom
      rcases hdom with ⟨hleft, _⟩
      have hsub : (((j' + 1 : ℕ) : ℤ) + 3 - 1, ((j' + 1 : ℕ) : ℤ) + 2 - 1) =
          ((j' : ℤ) + 3, (j' : ℤ) + 2) := by
        push_cast
        exact Prod.ext (by omega) (by omega)
      rw [hsub] at hleft
      exact ih j' (by omega) hleft

/-- **Example 3 (`fig:pascal`, L501)**: for every `k : ℕ`, the input `(k + 3, k + 2)` lies in
the base-case domain `baseCaseDomain pascal1 pascal2 pascalUnroll` (since `p1(n - 1, m)` hits
`m = n`), yet `pascal1` does not terminate within depth `k + 1`. -/
theorem pascal_bcpc_unbounded_depth (k : ℕ) :
    ((k : ℤ) + 3, (k : ℤ) + 2) ∈ baseCaseDomain pascal1 pascal2 pascalUnroll ∧
    ¬ (evalApprox pascal1 (k + 1) ((k : ℤ) + 3, (k : ℤ) + 2)).Dom := by
  refine ⟨?_, pascal1_not_dom_diag k k le_rfl⟩
  rw [baseCaseDomain_eq_getBaseCasePrecondition pascal1_nonNested pascal2_nonNested pascalUnroll 0]
  left
  rw [mem_getBaseCasePrecondition_iff, reachesBase_pascal1_left]
  omega

/-- Consequence of Example 3 (`fig:pascal`): no finite depth bound `d` suffices for
`DepthBoundedSymExec` on the base-case domain of `(pascal1, pascal2)`. -/
theorem pascal_not_depthBoundedSymExec (d : ℕ) :
    ¬ DepthBoundedSymExec pascal1 pascal2 (baseCaseDomain pascal1 pascal2 pascalUnroll) d := by
  rw [depthBoundedSymExec_iff]
  rintro ⟨hdom₁, _, _⟩
  have ⟨hmem, hnot⟩ := pascal_bcpc_unbounded_depth d
  have hsem : (sem pascal1 ((d : ℤ) + 3, (d : ℤ) + 2)).Dom :=
    Part.dom_iff_mem.mpr ⟨intPascal ((d : ℤ) + 3, (d : ℤ) + 2),
      (mem_sem_iff_exists_evalApprox pascal1 _ _).mpr
        ⟨d + 3, intPascal_mem_evalApprox_pascal1 (d + 2) _ (by omega)⟩⟩
  have hd : (evalApprox pascal1 d ((d : ℤ) + 3, (d : ℤ) + 2)).Dom := hdom₁ _ hmem hsem
  rcases Part.dom_iff_mem.mp hd with ⟨y, hy⟩
  exact hnot (Part.dom_iff_mem.mpr ⟨y, evalApprox_mono pascal1 (Nat.le_succ d) _ y hy⟩)

end Example3

end Papers.arxiv_2207_14364
