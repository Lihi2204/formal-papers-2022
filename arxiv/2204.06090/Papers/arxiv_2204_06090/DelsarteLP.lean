module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "Unique Optima of the Delsarte
   Linear Program", arXiv:2204.06090, https://arxiv.org/abs/2204.06090, DOI:
   https://doi.org/10.1007/s10623-023-01191-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Krawtchouk.Binary
public import PaperLib.InformationTheory.Coding.KrawtchoukPositivity
public import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# The Delsarte Linear Program: Primal, Dual, Duality, and Binary Codes

This module sets up the primal and dual Delsarte linear programs for binary coding parameters
`(n, d)` with $1 \le d \le n$, develops their exact convex-polytope and inequality-form LP
reductions on `LinearProgramming`, establishes weak duality, unconditional strong duality and
attainment, and complementary slackness, and connects binary codes via `TauCeti.codeDistCount`
and `TauCeti.krawtchouk`.

## Main declarations

- `Papers.«arxiv-2204.06090».primalObj`, `Papers.«arxiv-2204.06090».dualObj`,
  `Papers.«arxiv-2204.06090».quasicodeSupport`, `Papers.«arxiv-2204.06090».IsEvenQuasicode`,
  `Papers.«arxiv-2204.06090».IsQuasicode`, `Papers.«arxiv-2204.06090».IsPrimalOptimal`,
  `Papers.«arxiv-2204.06090».HasUniquePrimalOptimum`,
  `Papers.«arxiv-2204.06090».IsDelsarteDualFeasible`, `Papers.«arxiv-2204.06090».IsDualOptimal`,
  `Papers.«arxiv-2204.06090».HasUniqueDualOptimum`, `Papers.«arxiv-2204.06090».optimalValue`.
- `Papers.«arxiv-2204.06090».convex_isQuasicode`,
  `Papers.«arxiv-2204.06090».convex_isIneqPrimalFeasible`,
  `Papers.«arxiv-2204.06090».primalObj_le_two_pow`,
  `Papers.«arxiv-2204.06090».primal_feasible_zero`, `Papers.«arxiv-2204.06090».dual_feasible_ones`.
- `Papers.«arxiv-2204.06090».delsarteMatrix`, `Papers.«arxiv-2204.06090».delsarteRhs`,
  `Papers.«arxiv-2204.06090».delsarteCost`, `Papers.«arxiv-2204.06090».isIneqPrimalFeasible_iff`,
  `Papers.«arxiv-2204.06090».isIneqDualFeasible_iff`.
- `Papers.«arxiv-2204.06090».weak_duality`, `Papers.«arxiv-2204.06090».duality_gap_eq`,
  `Papers.«arxiv-2204.06090».complementary_slackness_iff`,
  `Papers.«arxiv-2204.06090».isPrimalOptimal_of_complementary_slackness`,
  `Papers.«arxiv-2204.06090».isDualOptimal_of_complementary_slackness`,
  `Papers.«arxiv-2204.06090».exists_primalOptimal_and_dualOptimal`,
  `Papers.«arxiv-2204.06090».optimalValue_eq_sInf_dualObj`,
  `Papers.«arxiv-2204.06090».one_le_optimalValue`.
- `Papers.«arxiv-2204.06090».codeDistDist`,
  `Papers.«arxiv-2204.06090».mem_quasicodeSupport_codeDistDist`,
  `Papers.«arxiv-2204.06090».codeDistDist_isQuasicode`,
  `Papers.«arxiv-2204.06090».codeDistDist_isQuasicode_of_hammingMinDist`,
  `Papers.«arxiv-2204.06090».code_card_le_optimalValue`,
  `Papers.«arxiv-2204.06090».codeDistDist_addSubgroup_eq_card`,
  `Papers.«arxiv-2204.06090».repCode3`, `Papers.«arxiv-2204.06090».repCode3_card`,
  `Papers.«arxiv-2204.06090».evenCode3`, `Papers.«arxiv-2204.06090».evenCode3_card`.

## Source correspondence

Formalizes Section 1 (`\label{eq: Delsarte inequalities}` and LP/dual/complementary slackness) of
Rupert Li, *Unique Optima of the Delsarte Linear Program*, `arXiv:2204.06090`
(`unique_optimum_LP.tex`).
-/

public section

namespace Papers.arxiv_2204_06090

open Finset
open scoped Matrix

/-! ### Objectives, Support, Feasibility, and Optimality -/

section Definitions

/-- Primal objective value `\sum_{i=0}^n A_i` of a vector `A : Fin (n + 1) → ℝ`. -/
def primalObj {n : ℕ} (A : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin (n + 1), A i

lemma primalObj_def {n : ℕ} (A : Fin (n + 1) → ℝ) :
    primalObj A = ∑ i : Fin (n + 1), A i := by rfl

@[simp]
theorem primalObj_zero (n : ℕ) : primalObj (0 : Fin (n + 1) → ℝ) = 0 := by
  simp [primalObj_def]

theorem primalObj_add {n : ℕ} (A B : Fin (n + 1) → ℝ) :
    primalObj (A + B) = primalObj A + primalObj B := by
  simp [primalObj_def, Finset.sum_add_distrib]

theorem primalObj_smul {n : ℕ} (r : ℝ) (A : Fin (n + 1) → ℝ) :
    primalObj (r • A) = r * primalObj A := by
  simp [primalObj_def, Finset.mul_sum]

/-- Dual objective value `\sum_{j=0}^n c_j \binom{n}{j}` of a dual vector
`c : Fin (n + 1) → ℝ`. -/
def dualObj (n : ℕ) (c : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j : Fin (n + 1), c j * (n.choose (j : ℕ) : ℝ)

lemma dualObj_def (n : ℕ) (c : Fin (n + 1) → ℝ) :
    dualObj n c = ∑ j : Fin (n + 1), c j * (n.choose (j : ℕ) : ℝ) := by rfl

@[simp]
theorem dualObj_zero (n : ℕ) : dualObj n (0 : Fin (n + 1) → ℝ) = 0 := by
  simp [dualObj_def]

theorem dualObj_add (n : ℕ) (c₁ c₂ : Fin (n + 1) → ℝ) :
    dualObj n (c₁ + c₂) = dualObj n c₁ + dualObj n c₂ := by
  simp [dualObj_def, add_mul, Finset.sum_add_distrib]

theorem dualObj_smul (n : ℕ) (r : ℝ) (c : Fin (n + 1) → ℝ) :
    dualObj n (r • c) = r * dualObj n c := by
  simp only [dualObj_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive-weight support `S = {i > 0 | A_i > 0}` of a quasicode candidate
`A : Fin (n + 1) → ℝ`. -/
def quasicodeSupport {n : ℕ} (A : Fin (n + 1) → ℝ) : Set ℕ :=
  {i : ℕ | 0 < i ∧ ∃ hi : i ≤ n, 0 < A ⟨i, Nat.lt_succ_of_le hi⟩}

lemma quasicodeSupport_def {n : ℕ} (A : Fin (n + 1) → ℝ) :
    quasicodeSupport A = {i : ℕ | 0 < i ∧ ∃ hi : i ≤ n, 0 < A ⟨i, Nat.lt_succ_of_le hi⟩} :=
  by rfl

@[simp, grind =]
theorem mem_quasicodeSupport {n : ℕ} {A : Fin (n + 1) → ℝ} {i : ℕ} :
    i ∈ quasicodeSupport A ↔ 0 < i ∧ ∃ hi : i ≤ n, 0 < A ⟨i, Nat.lt_succ_of_le hi⟩ :=
  by rfl

/-- Coordinate form of membership in `quasicodeSupport`. -/
theorem val_mem_quasicodeSupport {n : ℕ} {A : Fin (n + 1) → ℝ} {i : Fin (n + 1)} :
    (i : ℕ) ∈ quasicodeSupport A ↔ 0 < (i : ℕ) ∧ 0 < A i := by
  rw [mem_quasicodeSupport]
  constructor
  · rintro ⟨hi0, hi, hA⟩
    exact ⟨hi0, hA⟩
  · rintro ⟨hi0, hA⟩
    exact ⟨hi0, Nat.lt_succ_iff.mp i.isLt, hA⟩

/-- An even quasicode has support contained in the even integers. -/
def IsEvenQuasicode {n : ℕ} (A : Fin (n + 1) → ℝ) : Prop :=
  ∀ i ∈ quasicodeSupport A, Even i

lemma isEvenQuasicode_def {n : ℕ} (A : Fin (n + 1) → ℝ) :
    IsEvenQuasicode A = (∀ i ∈ quasicodeSupport A, Even i) := by rfl

@[grind =]
theorem isEvenQuasicode_iff {n : ℕ} {A : Fin (n + 1) → ℝ} :
    IsEvenQuasicode A ↔ ∀ i ∈ quasicodeSupport A, Even i := by rfl

/-- For a nonnegative vector `A`, `IsEvenQuasicode A` holds iff every odd coordinate vanishes. -/
theorem isEvenQuasicode_iff_odd_eq_zero {n : ℕ} {A : Fin (n + 1) → ℝ}
    (hnonneg : ∀ i : Fin (n + 1), 0 ≤ A i) :
    IsEvenQuasicode A ↔ ∀ i : Fin (n + 1), Odd (i : ℕ) → A i = 0 := by
  constructor
  · intro heven i hodd
    by_contra hne
    have hpos : 0 < A i := lt_of_le_of_ne (hnonneg i) (Ne.symm hne)
    have hi0 : 0 < (i : ℕ) := by
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
      · simp [hi] at hodd
      · exact hi
    have hmem : (i : ℕ) ∈ quasicodeSupport A := val_mem_quasicodeSupport.mpr ⟨hi0, hpos⟩
    exact (Nat.not_even_iff_odd.mpr hodd) (heven _ hmem)
  · intro hodd_zero i hi
    rcases Nat.even_or_odd i with hev | hod
    · exact hev
    · rcases hi with ⟨_, hile, hpos⟩
      have hz := hodd_zero ⟨i, Nat.lt_succ_of_le hile⟩ hod
      linarith

/-- Feasibility for the primal `(n, d)` Delsarte linear program: `A` is a quasicode iff
`A 0 = 1`, `A i ≥ 0` for all `i`, `A i = 0` for `1 ≤ i < d`, and the Delsarte inequalities
`\sum_{i=0}^n A_i K_j(i; n) ≥ 0` hold for all `1 ≤ j ≤ n`. -/
def IsQuasicode (n d : ℕ) (A : Fin (n + 1) → ℝ) : Prop :=
  A 0 = 1 ∧
    (∀ i : Fin (n + 1), 0 ≤ A i) ∧
    (∀ i : Fin (n + 1), 1 ≤ (i : ℕ) → (i : ℕ) < d → A i = 0) ∧
    (∀ j : Fin (n + 1), 1 ≤ (j : ℕ) →
      0 ≤ ∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))

lemma isQuasicode_def (n d : ℕ) (A : Fin (n + 1) → ℝ) :
    IsQuasicode n d A =
      (A 0 = 1 ∧ (∀ i : Fin (n + 1), 0 ≤ A i) ∧
        (∀ i : Fin (n + 1), 1 ≤ (i : ℕ) → (i : ℕ) < d → A i = 0) ∧
        (∀ j : Fin (n + 1), 1 ≤ (j : ℕ) →
          0 ≤ ∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))) :=
  by rfl

@[simp, grind =]
theorem isQuasicode_iff {n d : ℕ} {A : Fin (n + 1) → ℝ} :
    IsQuasicode n d A ↔
      A 0 = 1 ∧ (∀ i : Fin (n + 1), 0 ≤ A i) ∧
        (∀ i : Fin (n + 1), 1 ≤ (i : ℕ) → (i : ℕ) < d → A i = 0) ∧
        (∀ j : Fin (n + 1), 1 ≤ (j : ℕ) →
          0 ≤ ∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) :=
  by rfl

theorem IsQuasicode.zero_eq {n d : ℕ} {A : Fin (n + 1) → ℝ} (hA : IsQuasicode n d A) :
    A 0 = 1 := hA.1

theorem IsQuasicode.nonneg {n d : ℕ} {A : Fin (n + 1) → ℝ} (hA : IsQuasicode n d A)
    (i : Fin (n + 1)) : 0 ≤ A i := hA.2.1 i

theorem IsQuasicode.eq_zero_of_lt {n d : ℕ} {A : Fin (n + 1) → ℝ} (hA : IsQuasicode n d A)
    {i : Fin (n + 1)} (hi1 : 1 ≤ (i : ℕ)) (hid : (i : ℕ) < d) : A i = 0 :=
  hA.2.2.1 i hi1 hid

theorem IsQuasicode.krawtchouk_sum_nonneg {n d : ℕ} {A : Fin (n + 1) → ℝ}
    (hA : IsQuasicode n d A) (j : Fin (n + 1)) :
    0 ≤ ∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
  · have hsum : ∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
        ∑ i : Fin (n + 1), A i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hj0, TauCeti.krawtchouk_zero, Int.cast_one, mul_one]
    rw [hsum]
    exact Finset.sum_nonneg fun i _ ↦ hA.nonneg i
  · exact hA.2.2.2 j hjpos

theorem IsQuasicode.support_subset {n d : ℕ} {A : Fin (n + 1) → ℝ} (hA : IsQuasicode n d A)
    {i : ℕ} (hi : i ∈ quasicodeSupport A) : d ≤ i ∧ i ≤ n := by
  rcases hi with ⟨hi0, hin, hpos⟩
  refine ⟨?_, hin⟩
  by_contra hlt
  have hzero := hA.eq_zero_of_lt (i := ⟨i, Nat.lt_succ_of_le hin⟩) hi0 (not_le.mp hlt)
  linarith

/-- If `d₂ ≤ d₁`, every `(n, d₁)`-quasicode is also an `(n, d₂)`-quasicode. -/
theorem IsQuasicode.mono_dist {n d₁ d₂ : ℕ} {A : Fin (n + 1) → ℝ} (hd : d₂ ≤ d₁)
    (hA : IsQuasicode n d₁ A) : IsQuasicode n d₂ A :=
  ⟨hA.zero_eq, hA.nonneg, fun _ hi1 hid₂ ↦ hA.eq_zero_of_lt hi1 (lt_of_lt_of_le hid₂ hd),
    hA.2.2.2⟩

/-- Primal optimality for the `(n, d)` Delsarte linear program: `A` is a quasicode maximizing
`primalObj A'`. -/
def IsPrimalOptimal (n d : ℕ) (A : Fin (n + 1) → ℝ) : Prop :=
  IsQuasicode n d A ∧ ∀ A', IsQuasicode n d A' → primalObj A' ≤ primalObj A

lemma isPrimalOptimal_def (n d : ℕ) (A : Fin (n + 1) → ℝ) :
    IsPrimalOptimal n d A =
      (IsQuasicode n d A ∧ ∀ A', IsQuasicode n d A' → primalObj A' ≤ primalObj A) := by rfl

@[grind =]
theorem isPrimalOptimal_iff {n d : ℕ} {A : Fin (n + 1) → ℝ} :
    IsPrimalOptimal n d A ↔
      IsQuasicode n d A ∧ ∀ A', IsQuasicode n d A' → primalObj A' ≤ primalObj A :=
  by rfl

theorem IsPrimalOptimal.isQuasicode {n d : ℕ} {A : Fin (n + 1) → ℝ}
    (hA : IsPrimalOptimal n d A) : IsQuasicode n d A := hA.1

theorem IsPrimalOptimal.le_primalObj {n d : ℕ} {A A' : Fin (n + 1) → ℝ}
    (hA : IsPrimalOptimal n d A) (hA' : IsQuasicode n d A') :
    primalObj A' ≤ primalObj A := hA.2 A' hA'

/-- Existence and uniqueness of a primal optimum for the `(n, d)` Delsarte LP. -/
def HasUniquePrimalOptimum (n d : ℕ) : Prop :=
  ∃! A : Fin (n + 1) → ℝ, IsPrimalOptimal n d A

lemma hasUniquePrimalOptimum_def (n d : ℕ) :
    HasUniquePrimalOptimum n d = (∃! A : Fin (n + 1) → ℝ, IsPrimalOptimal n d A) := by rfl

/-- Feasibility for the dual `(n, d)` Delsarte linear program: `c 0 = 1`, `c j ≥ 0` for all `j`,
and `\sum_{j=0}^n c_j K_j(i; n) ≤ 0` for all `d ≤ i ≤ n`. -/
def IsDelsarteDualFeasible (n d : ℕ) (c : Fin (n + 1) → ℝ) : Prop :=
  c 0 = 1 ∧
    (∀ j : Fin (n + 1), 0 ≤ c j) ∧
    (∀ i : Fin (n + 1), d ≤ (i : ℕ) →
      ∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) ≤ 0)

lemma isDelsarteDualFeasible_def (n d : ℕ) (c : Fin (n + 1) → ℝ) :
    IsDelsarteDualFeasible n d c =
      (c 0 = 1 ∧ (∀ j : Fin (n + 1), 0 ≤ c j) ∧
        (∀ i : Fin (n + 1), d ≤ (i : ℕ) →
          ∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) ≤ 0)) :=
  by rfl

@[simp, grind =]
theorem isDelsarteDualFeasible_iff {n d : ℕ} {c : Fin (n + 1) → ℝ} :
    IsDelsarteDualFeasible n d c ↔
      c 0 = 1 ∧ (∀ j : Fin (n + 1), 0 ≤ c j) ∧
        (∀ i : Fin (n + 1), d ≤ (i : ℕ) →
          ∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) ≤ 0) :=
  by rfl

theorem IsDelsarteDualFeasible.zero_eq {n d : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : IsDelsarteDualFeasible n d c) : c 0 = 1 := hc.1

theorem IsDelsarteDualFeasible.nonneg {n d : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : IsDelsarteDualFeasible n d c) (j : Fin (n + 1)) : 0 ≤ c j := hc.2.1 j

theorem IsDelsarteDualFeasible.krawtchouk_sum_nonpos {n d : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : IsDelsarteDualFeasible n d c) {i : Fin (n + 1)} (hi : d ≤ (i : ℕ)) :
    ∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) ≤ 0 :=
  hc.2.2 i hi

/-- Every dual feasible vector has objective value at least `1`. -/
theorem IsDelsarteDualFeasible.one_le_dualObj {n d : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : IsDelsarteDualFeasible n d c) : 1 ≤ dualObj n c := by
  rw [dualObj_def, Fin.sum_univ_succ]
  simp only [Fin.val_zero, hc.zero_eq, Nat.choose_zero_right, Nat.cast_one, mul_one]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hc.nonneg j.succ) (Nat.cast_nonneg _))

/-- Existence of a dual feasible vector implies `1 ≤ d` (since the `i = 0` dual inequality is
incompatible with `1 ≤ dualObj n c`). -/
theorem IsDelsarteDualFeasible.one_le_dist {n d : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : IsDelsarteDualFeasible n d c) : 1 ≤ d := by
  by_contra hlt
  have hd0 : d = 0 := by omega
  have h0 := hc.krawtchouk_sum_nonpos (i := 0) (by omega)
  simp only [Fin.val_zero, Krawtchouk.tauCeti_two_eval_zero, Int.cast_natCast,
    ← dualObj_def] at h0
  linarith [hc.one_le_dualObj]

/-- Dual optimality for the `(n, d)` Delsarte linear program: `c` is dual feasible and minimizes
`dualObj n c'`. -/
def IsDualOptimal (n d : ℕ) (c : Fin (n + 1) → ℝ) : Prop :=
  IsDelsarteDualFeasible n d c ∧ ∀ c', IsDelsarteDualFeasible n d c' → dualObj n c ≤ dualObj n c'

lemma isDualOptimal_def (n d : ℕ) (c : Fin (n + 1) → ℝ) :
    IsDualOptimal n d c =
      (IsDelsarteDualFeasible n d c ∧
        ∀ c', IsDelsarteDualFeasible n d c' → dualObj n c ≤ dualObj n c') := by rfl

@[grind =]
theorem isDualOptimal_iff {n d : ℕ} {c : Fin (n + 1) → ℝ} :
    IsDualOptimal n d c ↔
      IsDelsarteDualFeasible n d c ∧
        ∀ c', IsDelsarteDualFeasible n d c' → dualObj n c ≤ dualObj n c' :=
  by rfl

theorem IsDualOptimal.isDelsarteDualFeasible {n d : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : IsDualOptimal n d c) : IsDelsarteDualFeasible n d c := hc.1

theorem IsDualOptimal.dualObj_le {n d : ℕ} {c c' : Fin (n + 1) → ℝ}
    (hc : IsDualOptimal n d c) (hc' : IsDelsarteDualFeasible n d c') :
    dualObj n c ≤ dualObj n c' := hc.2 c' hc'

/-- Existence and uniqueness of a dual optimum for the `(n, d)` Delsarte LP. -/
def HasUniqueDualOptimum (n d : ℕ) : Prop :=
  ∃! c : Fin (n + 1) → ℝ, IsDualOptimal n d c

lemma hasUniqueDualOptimum_def (n d : ℕ) :
    HasUniqueDualOptimum n d = (∃! c : Fin (n + 1) → ℝ, IsDualOptimal n d c) := by rfl

/-- Optimal objective value of the primal `(n, d)` Delsarte linear program. -/
noncomputable def optimalValue (n d : ℕ) : ℝ :=
  sSup (primalObj '' {A : Fin (n + 1) → ℝ | IsQuasicode n d A})

lemma optimalValue_def (n d : ℕ) :
    optimalValue n d = sSup (primalObj '' {A : Fin (n + 1) → ℝ | IsQuasicode n d A}) := by rfl

end Definitions

/-! ### Convexity, Explicit Feasible Points, and Boundedness -/

section PolytopeProperties

/-- The primal Delsarte feasible region is convex in `Fin (n + 1) → ℝ`. -/
theorem convex_isQuasicode (n d : ℕ) :
    Convex ℝ {A : Fin (n + 1) → ℝ | IsQuasicode n d A} := by
  intro A₁ hA₁ A₂ hA₂ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hA₁.zero_eq, hA₂.zero_eq, hab]
  · intro i
    exact add_nonneg (mul_nonneg ha (hA₁.nonneg i)) (mul_nonneg hb (hA₂.nonneg i))
  · intro i hi1 hid
    simp [hA₁.eq_zero_of_lt hi1 hid, hA₂.eq_zero_of_lt hi1 hid]
  · intro j hj1
    have hlin :
        (∑ i : Fin (n + 1),
          (a • A₁ + b • A₂) i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) =
          a * (∑ i : Fin (n + 1), A₁ i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) +
            b * (∑ i : Fin (n + 1), A₂ i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlin]
    exact add_nonneg (mul_nonneg ha (hA₁.krawtchouk_sum_nonneg j))
      (mul_nonneg hb (hA₂.krawtchouk_sum_nonneg j))

/-- The trivial singleton distribution `(1, 0, ..., 0)` is primal feasible for all `(n, d)`. -/
theorem primal_feasible_zero (n d : ℕ) :
    IsQuasicode n d (fun i : Fin (n + 1) ↦ if i = 0 then (1 : ℝ) else 0) := by
  refine ⟨by simp, fun i ↦ ?_, fun i hi1 _ ↦ ?_, fun j _ ↦ ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · have hne : i ≠ 0 := fun h ↦ by simp [h] at hi1
    simp [hne]
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Fin.val_zero, Krawtchouk.tauCeti_two_eval_zero, Int.cast_natCast]
    exact Nat.cast_nonneg _

/-- The all-ones vector `(1, 1, ..., 1)` is dual feasible for every `n` and `1 ≤ d`. -/
theorem dual_feasible_ones {n d : ℕ} (hd : 1 ≤ d) :
    IsDelsarteDualFeasible n d (fun _ : Fin (n + 1) ↦ (1 : ℝ)) := by
  refine ⟨rfl, fun _ ↦ zero_le_one, fun i hi ↦ ?_⟩
  have hi0 : (i : ℕ) ≠ 0 := by omega
  have hcol := congrArg (Int.cast (R := ℝ))
    (Krawtchouk.sum_tauCeti_two_col (n := n) (Nat.lt_succ_iff.mp i.isLt))
  push_cast at hcol
  rw [← Fin.sum_univ_eq_sum_range] at hcol
  simp only [one_mul]
  split_ifs at hcol
  · exact absurd ‹(i : ℕ) = 0› hi0
  · exact hcol.le

/-- Any primal quasicode satisfies `primalObj A ≤ 2 ^ n`. -/
theorem primalObj_le_two_pow {n d : ℕ} {A : Fin (n + 1) → ℝ} (hA : IsQuasicode n d A) :
    primalObj A ≤ (2 : ℝ) ^ n := by
  have hsum_ge : primalObj A ≤
      ∑ j : Fin (n + 1),
        ∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) := by
    rw [Fin.sum_univ_succ]
    have h0 : ∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n ((0 : Fin (n + 1)) : ℕ) (i : ℕ) :
        ℝ) = primalObj A := by
      rw [primalObj_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [TauCeti.krawtchouk_zero]
    rw [h0]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hA.krawtchouk_sum_nonneg j.succ)
  have hswap :
      (∑ j : Fin (n + 1),
          ∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) =
        (2 : ℝ) ^ n := by
    rw [Finset.sum_comm]
    have hterm : ∀ i : Fin (n + 1),
        (∑ j : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) =
          if i = 0 then (2 : ℝ) ^ n else 0 := by
      intro i
      rw [← Finset.mul_sum]
      have hcol := congrArg (Int.cast (R := ℝ))
        (Krawtchouk.sum_tauCeti_two_col (n := n) (Nat.lt_succ_iff.mp i.isLt))
      push_cast at hcol
      rw [← Fin.sum_univ_eq_sum_range] at hcol
      rw [hcol]
      by_cases hi0 : i = 0
      · subst hi0
        simp [hA.zero_eq]
      · have hne : (i : ℕ) ≠ 0 := Fin.val_ne_of_ne hi0
        simp [hi0, hne]
    simp [hterm]
  exact hsum_ge.trans_eq hswap

/-- The primal Delsarte objective image is bounded above by `2 ^ n`. -/
theorem bddAbove_primalObj (n d : ℕ) :
    BddAbove (primalObj '' {A : Fin (n + 1) → ℝ | IsQuasicode n d A}) :=
  ⟨(2 : ℝ) ^ n, by rintro _ ⟨A, hA, rfl⟩; exact primalObj_le_two_pow hA⟩

end PolytopeProperties

/-! ### Canonical Inequality-Form Linear Program Bridge -/

section InequalityLPBridge

/-- Coefficient matrix `M_{j, k} = K_{j+1}(d + k; n)` for the inequality-form reduction on
decision variables `(A_d, ..., A_n) : Fin (n - d + 1) → ℝ`. -/
def delsarteMatrix (n d : ℕ) : Matrix (Fin n) (Fin (n - d + 1)) ℝ :=
  Matrix.of fun (j : Fin n) (k : Fin (n - d + 1)) ↦
    (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) (d + (k : ℕ)) : ℝ)

lemma delsarteMatrix_def (n d : ℕ) :
    delsarteMatrix n d =
      Matrix.of fun (j : Fin n) (k : Fin (n - d + 1)) ↦
        (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) (d + (k : ℕ)) : ℝ) := by rfl

@[simp, grind =]
lemma delsarteMatrix_apply (n d : ℕ) (j : Fin n) (k : Fin (n - d + 1)) :
    delsarteMatrix n d j k = (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) (d + (k : ℕ)) : ℝ) := by rfl

/-- Right-hand side vector `-\binom{n}{j+1}` of the primal inequality system. -/
def delsarteRhs (n : ℕ) (j : Fin n) : ℝ := -(n.choose ((j : ℕ) + 1) : ℝ)

lemma delsarteRhs_def (n : ℕ) :
    delsarteRhs n = fun j : Fin n ↦ -(n.choose ((j : ℕ) + 1) : ℝ) := by rfl

@[simp, grind =]
lemma delsarteRhs_apply (n : ℕ) (j : Fin n) :
    delsarteRhs n j = -(n.choose ((j : ℕ) + 1) : ℝ) := by rfl

/-- Constant cost vector `(-1, ..., -1)` converting primal maximization into minimization in
`LinearProgramming.IsIneqPrimalOptimal`. -/
def delsarteCost (n d : ℕ) (_ : Fin (n - d + 1)) : ℝ := -1

lemma delsarteCost_def (n d : ℕ) : delsarteCost n d = fun _ : Fin (n - d + 1) ↦ (-1 : ℝ) := by rfl

@[simp, grind =]
lemma delsarteCost_apply (n d : ℕ) (k : Fin (n - d + 1)) : delsarteCost n d k = -1 := by rfl

/-- Embedding a truncated vector `x : Fin (n - d + 1) → ℝ` (representing `A_d, ..., A_n`) into
`Fin (n + 1) → ℝ` by setting `A_0 = 1` and `A_i = 0` for `1 ≤ i < d`. -/
def extendTruncPrimal (n d : ℕ) (x : Fin (n - d + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun (i : Fin (n + 1)) ↦
    if (i : ℕ) = 0 then 1
    else if hi : d ≤ (i : ℕ) then x ⟨(i : ℕ) - d, by have := i.isLt; omega⟩
    else 0

lemma extendTruncPrimal_def (n d : ℕ) (x : Fin (n - d + 1) → ℝ) :
    extendTruncPrimal n d x =
      fun (i : Fin (n + 1)) ↦ if (i : ℕ) = 0 then 1
        else if hi : d ≤ (i : ℕ) then x ⟨(i : ℕ) - d, by have := i.isLt; omega⟩ else 0 := by rfl

@[simp]
lemma extendTruncPrimal_zero {n d : ℕ} (x : Fin (n - d + 1) → ℝ) :
    extendTruncPrimal n d x 0 = 1 := by
  simp [extendTruncPrimal_def]

lemma extendTruncPrimal_add_dist {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (x : Fin (n - d + 1) → ℝ) (k : Fin (n - d + 1)) :
    extendTruncPrimal n d x ⟨d + (k : ℕ), by have := k.isLt; omega⟩ = x k := by
  have hk_lt : (k : ℕ) < n - d + 1 := k.isLt
  have hd_ne : d + (k : ℕ) ≠ 0 := by omega
  have hd_le : d ≤ d + (k : ℕ) := Nat.le_add_right d _
  simp only [extendTruncPrimal_def, hd_ne, ↓reduceIte, hd_le, ↓reduceDIte, Nat.add_sub_cancel_left,
    Fin.eta]

/-- Truncating `A : Fin (n + 1) → ℝ` to `(A_d, ..., A_n) : Fin (n - d + 1) → ℝ`. -/
def truncPrimal {n d : ℕ} (hdn : d ≤ n) (A : Fin (n + 1) → ℝ) : Fin (n - d + 1) → ℝ :=
  fun (k : Fin (n - d + 1)) ↦ A ⟨d + (k : ℕ), by have := k.isLt; omega⟩

lemma truncPrimal_def {n d : ℕ} (hdn : d ≤ n) (A : Fin (n + 1) → ℝ) :
    truncPrimal hdn A = fun (k : Fin (n - d + 1)) ↦ A ⟨d + (k : ℕ), by have := k.isLt; omega⟩ :=
  by rfl

@[simp, grind =]
lemma truncPrimal_apply {n d : ℕ} (hdn : d ≤ n) (A : Fin (n + 1) → ℝ)
    (k : Fin (n - d + 1)) : truncPrimal hdn A k = A ⟨d + (k : ℕ), by have := k.isLt; omega⟩ := by
      rfl

lemma truncPrimal_extendTruncPrimal {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (x : Fin (n - d + 1) → ℝ) : truncPrimal hdn (extendTruncPrimal n d x) = x := by
  ext k
  rw [truncPrimal_apply]
  exact extendTruncPrimal_add_dist hd1 hdn x k

lemma extendTruncPrimal_truncPrimal {n d : ℕ} (hdn : d ≤ n)
    {A : Fin (n + 1) → ℝ} (h0 : A 0 = 1)
    (hvan : ∀ i : Fin (n + 1), 1 ≤ (i : ℕ) → (i : ℕ) < d → A i = 0) :
    extendTruncPrimal n d (truncPrimal hdn A) = A := by
  ext i
  rw [extendTruncPrimal_def]
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · have hi_eq : i = 0 := Fin.ext hi0
    simp [hi_eq, h0]
  · have hi0' : (i : ℕ) ≠ 0 := by omega
    by_cases hid : d ≤ (i : ℕ)
    · simp only [hi0', ↓reduceIte, hid, ↓reduceDIte, truncPrimal_apply]
      exact congrArg A (Fin.ext (Nat.add_sub_cancel' hid))
    · have hidlt : (i : ℕ) < d := lt_of_not_ge hid
      simp [hi0', hid, hvan i hipos hidlt]

private lemma sum_extendTruncPrimal_mul {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (x : Fin (n - d + 1) → ℝ) (f : ℕ → ℝ) :
    ∑ i : Fin (n + 1), extendTruncPrimal n d x i * f (i : ℕ) =
      f 0 + ∑ k : Fin (n - d + 1), x k * f (d + (k : ℕ)) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, extendTruncPrimal_zero, one_mul]
  congr 1
  let g : ℕ → ℝ := fun i ↦ if hi : d ≤ i + 1 ∧ i < n then x ⟨i + 1 - d, by omega⟩ * f (i + 1) else 0
  have hsum :
      ∑ i : Fin n, extendTruncPrimal n d x i.succ * f (i.succ : ℕ) =
        ∑ i ∈ Finset.range n, g i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_lt : (i : ℕ) < n := i.isLt
    rw [extendTruncPrimal_def]
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
    by_cases hid : d ≤ (i : ℕ) + 1
    · simp only [hid, ↓reduceDIte]
      dsimp only [g]
      split_ifs with hpair
      · rfl
      · exact absurd ⟨hid, hi_lt⟩ hpair
    · simp only [hid, ↓reduceDIte, zero_mul]
      dsimp only [g]
      split_ifs with hpair
      · exact absurd hpair.1 hid
      · rfl
  rw [hsum]
  have hsplit : n = (d - 1) + (n - d + 1) := by omega
  conv_lhs => rw [hsplit, Finset.sum_range_add]
  have hzero : ∑ i ∈ Finset.range (d - 1), g i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt := Finset.mem_range.mp hi
    have hnot : ¬ (d ≤ i + 1 ∧ i < n) := by omega
    simp only [g, hnot, ↓reduceDIte]
  rw [hzero, zero_add, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_lt : (k : ℕ) < n - d + 1 := k.isLt
  have hpair : d ≤ d - 1 + (k : ℕ) + 1 ∧ d - 1 + (k : ℕ) < n := by omega
  dsimp only [g]
  split_ifs
  exact congrArg₂ (· * ·) (congrArg x (Fin.ext (by dsimp only; omega))) (congrArg f (by omega))

@[simp]
lemma primalObj_extendTruncPrimal {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (x : Fin (n - d + 1) → ℝ) :
    primalObj (extendTruncPrimal n d x) = 1 - delsarteCost n d ⬝ᵥ x := by
  have hsum := sum_extendTruncPrimal_mul hd1 hdn x (fun _ ↦ 1)
  simp only [mul_one] at hsum
  rw [primalObj_def, hsum, delsarteCost_def, dotProduct]
  simp only [neg_mul, one_mul, Finset.sum_neg_distrib]
  ring

lemma isIneqPrimalFeasible_iff {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (x : Fin (n - d + 1) → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible (delsarteMatrix n d) (delsarteRhs n) x ↔
      IsQuasicode n d (extendTruncPrimal n d x) := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, isQuasicode_iff]
  constructor
  · rintro ⟨hineq, hnonneg⟩
    refine ⟨extendTruncPrimal_zero x, ?_, ?_, ?_⟩
    · intro i
      rw [extendTruncPrimal_def]
      dsimp only
      split_ifs
      · exact zero_le_one
      · exact hnonneg _
      · exact le_rfl
    · intro i hi1 hid
      have hi0 : (i : ℕ) ≠ 0 := by omega
      have hnot : ¬ d ≤ (i : ℕ) := by omega
      rw [extendTruncPrimal_def]
      simp only [hi0, ↓reduceIte, hnot, ↓reduceDIte]
    · intro j hj1
      have hj_lt : (j : ℕ) < n + 1 := j.isLt
      obtain ⟨j', hj'⟩ : ∃ j' : Fin n, (j' : ℕ) + 1 = (j : ℕ) :=
        ⟨⟨(j : ℕ) - 1, by omega⟩, Nat.sub_add_cancel hj1⟩
      have hjineq := hineq j'
      rw [delsarteRhs_apply, Matrix.mulVec, dotProduct] at hjineq
      have hsum := sum_extendTruncPrimal_mul hd1 hdn x
        (fun i ↦ (TauCeti.krawtchouk 2 n (j : ℕ) i : ℝ))
      rw [Krawtchouk.tauCeti_two_eval_zero, Int.cast_natCast, ← hj'] at hsum
      have hmatch :
          ∑ k : Fin (n - d + 1),
            delsarteMatrix n d j' k * x k =
            ∑ k : Fin (n - d + 1),
              x k * (TauCeti.krawtchouk 2 n ((j' : ℕ) + 1) (d + (k : ℕ)) : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [delsarteMatrix_apply, mul_comm]
      rw [hmatch] at hjineq
      rw [← hj']
      linarith
  · rintro ⟨_, hnonneg, _, hdelsarte⟩
    refine ⟨fun j' ↦ ?_, fun k ↦ ?_⟩
    · have hj := hdelsarte j'.succ (by simp)
      have hsum := sum_extendTruncPrimal_mul hd1 hdn x
        (fun i ↦ (TauCeti.krawtchouk 2 n ((j' : ℕ) + 1) i : ℝ))
      rw [Krawtchouk.tauCeti_two_eval_zero, Int.cast_natCast] at hsum
      simp only [Fin.val_succ] at hj
      rw [delsarteRhs_apply, Matrix.mulVec, dotProduct]
      have hmatch :
          ∑ k : Fin (n - d + 1), delsarteMatrix n d j' k * x k =
            ∑ k : Fin (n - d + 1),
              x k * (TauCeti.krawtchouk 2 n ((j' : ℕ) + 1) (d + (k : ℕ)) : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [delsarteMatrix_apply, mul_comm]
      rw [hmatch]
      linarith
    · rw [← extendTruncPrimal_add_dist hd1 hdn x k]
      exact hnonneg _

/-- The inequality-form primal Delsarte feasible region is convex in
`Fin (n - d + 1) → ℝ`. -/
theorem convex_isIneqPrimalFeasible (n d : ℕ) :
    Convex ℝ
      {x : Fin (n - d + 1) → ℝ |
        LinearProgramming.IsIneqPrimalFeasible (delsarteMatrix n d) (delsarteRhs n) x} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, LinearProgramming.isIneqPrimalFeasible_iff] at hx₁ hx₂ ⊢
  refine ⟨fun j ↦ ?_, fun k ↦ add_nonneg (mul_nonneg ha (hx₁.2 k)) (mul_nonneg hb (hx₂.2 k))⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hx₁.1 j) ha
  have h2 := mul_le_mul_of_nonneg_left (hx₂.1 j) hb
  calc
    delsarteRhs n j = (a + b) * delsarteRhs n j := by rw [hab, one_mul]
    _ = a * delsarteRhs n j + b * delsarteRhs n j := add_mul a b _
    _ ≤ a * (delsarteMatrix n d *ᵥ x₁) j + b * (delsarteMatrix n d *ᵥ x₂) j := add_le_add h1 h2

/-- Embedding a truncated dual vector `y : Fin n → ℝ` (representing `c_1, ..., c_n`) into
`Fin (n + 1) → ℝ` by setting `c_0 = 1`. -/
def extendTruncDual (n : ℕ) (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons 1 y

lemma extendTruncDual_def (n : ℕ) (y : Fin n → ℝ) :
    extendTruncDual n y = Fin.cons 1 y := by rfl

@[simp]
lemma extendTruncDual_zero (n : ℕ) (y : Fin n → ℝ) :
    extendTruncDual n y 0 = 1 := by
  simp [extendTruncDual_def]

@[simp]
lemma extendTruncDual_succ (n : ℕ) (y : Fin n → ℝ) (j : Fin n) :
    extendTruncDual n y j.succ = y j := by
  simp [extendTruncDual_def]

@[simp]
lemma dualObj_extendTruncDual (n : ℕ) (y : Fin n → ℝ) :
    dualObj n (extendTruncDual n y) = 1 - delsarteRhs n ⬝ᵥ y := by
  rw [dualObj_def, Fin.sum_univ_succ]
  simp only [Fin.val_zero, extendTruncDual_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Fin.val_succ, extendTruncDual_succ, delsarteRhs_def, dotProduct, neg_mul,
    Finset.sum_neg_distrib]
  have hmatch :
      ∑ j : Fin n, y j * (n.choose ((j : ℕ) + 1) : ℝ) =
        ∑ j : Fin n, (n.choose ((j : ℕ) + 1) : ℝ) * y j := by
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  linarith

lemma isIneqDualFeasible_iff {n d : ℕ} (hdn : d ≤ n) (y : Fin n → ℝ) :
    LinearProgramming.IsIneqDualFeasible (delsarteMatrix n d) (delsarteCost n d) y ↔
      IsDelsarteDualFeasible n d (extendTruncDual n y) := by
  rw [LinearProgramming.isIneqDualFeasible_iff, isDelsarteDualFeasible_iff]
  constructor
  · rintro ⟨hle, hnonneg⟩
    refine ⟨extendTruncDual_zero n y, fun j ↦ ?_, fun i hi ↦ ?_⟩
    · refine Fin.cases (by simp) (fun j' ↦ by simp [hnonneg j']) j
    · have hi_lt : (i : ℕ) < n + 1 := i.isLt
      obtain ⟨k, hk⟩ : ∃ k : Fin (n - d + 1), d + (k : ℕ) = (i : ℕ) :=
        ⟨⟨(i : ℕ) - d, by omega⟩, Nat.add_sub_cancel' hi⟩
      have hlek := hle k
      rw [delsarteCost_apply, Matrix.mulVec, dotProduct] at hlek
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, extendTruncDual_zero, Krawtchouk.tauCeti_two_zero, Int.cast_one,
        mul_one, Fin.val_succ, extendTruncDual_succ]
      have hmatch :
          ∑ j : Fin n, y j * (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) (i : ℕ) : ℝ) =
            ∑ j : Fin n, (delsarteMatrix n d)ᵀ k j * y j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.transpose_apply, delsarteMatrix_apply, hk, mul_comm]
      rw [hmatch]
      linarith
  · rintro ⟨_, hnonneg, hdual⟩
    refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
    · have hk_lt : (k : ℕ) < n - d + 1 := k.isLt
      have hi := hdual ⟨d + (k : ℕ), by omega⟩ (by simp)
      rw [Fin.sum_univ_succ] at hi
      simp only [Fin.val_zero, extendTruncDual_zero, Krawtchouk.tauCeti_two_zero, Int.cast_one,
        mul_one, Fin.val_succ, extendTruncDual_succ] at hi
      rw [delsarteCost_apply, Matrix.mulVec, dotProduct]
      have hmatch :
          ∑ j : Fin n, (delsarteMatrix n d)ᵀ k j * y j =
            ∑ j : Fin n, y j * (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) (d + (k : ℕ)) : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.transpose_apply, delsarteMatrix_apply, mul_comm]
      rw [hmatch]
      linarith
    · simpa using hnonneg j.succ

end InequalityLPBridge

/-! ### Duality, Complementary Slackness, and Attainment -/

section Duality

/-- Exact duality gap identity for any primal quasicode `A` and dual feasible `c`:
`dualObj n c - primalObj A = ∑_{i ≥ d} A_i (-∑_j c_j K_j(i)) + ∑_{j ≥ 1} c_j (∑_i A_i K_j(i))`.
-/
theorem duality_gap_eq {n d : ℕ} {A c : Fin (n + 1) → ℝ} (hA : IsQuasicode n d A)
    (hc : IsDelsarteDualFeasible n d c) :
    dualObj n c - primalObj A =
      (∑ i : Fin (n + 1),
        if d ≤ (i : ℕ) then
          A i * -(∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))
        else 0) +
      ∑ j : Fin (n + 1),
        if 1 ≤ (j : ℕ) then
          c j * (∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))
        else 0 := by
  have hd1 : 1 ≤ d := hc.one_le_dist
  let term (i j : Fin (n + 1)) : ℝ :=
    A i * c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)
  have hS :
      (∑ i : Fin (n + 1),
        A i * -(∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))) =
        -∑ i : Fin (n + 1), ∑ j : Fin (n + 1), term i j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by simp only [term]; ring
  have h1 :
      (∑ i : Fin (n + 1),
        if d ≤ (i : ℕ) then
          A i * -(∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))
        else 0) =
        dualObj n c - ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), term i j := by
    have hdiff :
        (∑ i : Fin (n + 1),
          if d ≤ (i : ℕ) then
            A i * -(∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))
          else 0) =
          (∑ i : Fin (n + 1),
            A i * -(∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))) +
            dualObj n c := by
      rw [Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_succ]
      have hd0 : ¬ d ≤ ((0 : Fin (n + 1)) : ℕ) := by simp only [Fin.val_zero]; omega
      have hterm0 :
          A 0 * -(∑ j : Fin (n + 1),
            c j * (TauCeti.krawtchouk 2 n (j : ℕ) ((0 : Fin (n + 1)) : ℕ) : ℝ)) =
            -dualObj n c := by
        simp [hA.zero_eq, dualObj_def]
      have hrest :
          ∑ i : Fin n,
            (if d ≤ (i.succ : ℕ) then
              A i.succ *
                -(∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i.succ : ℕ) : ℝ))
            else 0) =
            ∑ i : Fin n,
              A i.succ *
                -(∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i.succ : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hid
        · rfl
        · have hlt : (i.succ : ℕ) < d := lt_of_not_ge hid
          have hzi := hA.eq_zero_of_lt (Nat.succ_le_succ (Nat.zero_le _)) hlt
          rw [hzi, zero_mul]
      simp only [hd0, ↓reduceIte, zero_add]
      rw [hrest, hterm0]
      ring
    linarith [hS, hdiff]
  have h2 :
      (∑ j : Fin (n + 1),
        if 1 ≤ (j : ℕ) then
          c j * (∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))
        else 0) =
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), term i j) - primalObj A := by
    have hsplitj :
        (∑ j : Fin (n + 1),
          c j * (∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))) =
          primalObj A +
            ∑ j : Fin n,
              c j.succ *
                (∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j.succ : ℕ) (i : ℕ) : ℝ)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, hc.zero_eq, one_mul, TauCeti.krawtchouk_zero, Int.cast_one,
        mul_one, primalObj_def]
    have hsucc :
        (∑ j : Fin (n + 1),
          if 1 ≤ (j : ℕ) then
            c j * (∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))
          else 0) =
          ∑ j : Fin n,
            c j.succ *
              (∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j.succ : ℕ) (i : ℕ) : ℝ)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, not_le.mpr zero_lt_one, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : 1 ≤ (j.succ : ℕ) := Nat.succ_le_succ (Nat.zero_le _)
      simp only [hj, ↓reduceIte]
    have hcomm :
        (∑ j : Fin (n + 1),
          c j * (∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))) =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), term i j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [term]
        ring
    linarith
  linarith

/-- **Weak duality** for the Delsarte linear program: every feasible primal quasicode `A`
and dual feasible `c` satisfy `primalObj A ≤ dualObj n c`. -/
theorem weak_duality {n d : ℕ} {A c : Fin (n + 1) → ℝ} (hA : IsQuasicode n d A)
    (hc : IsDelsarteDualFeasible n d c) : primalObj A ≤ dualObj n c := by
  have h1 : 0 ≤ ∑ i : Fin (n + 1),
      if d ≤ (i : ℕ) then
        A i * -(∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))
      else 0 := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    split_ifs with hid
    · exact mul_nonneg (hA.nonneg i) (neg_nonneg.mpr (hc.krawtchouk_sum_nonpos hid))
    · exact le_rfl
  have h2 : 0 ≤ ∑ j : Fin (n + 1),
      if 1 ≤ (j : ℕ) then
        c j * (∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))
      else 0 := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs with hj1
    · exact mul_nonneg (hc.nonneg j) (hA.krawtchouk_sum_nonneg j)
    · exact le_rfl
  linarith [duality_gap_eq hA hc]

/-- **Complementary slackness** for the Delsarte LP: for primal feasible `A` and dual feasible `c`,
`primalObj A = dualObj n c` holds iff every positive `A_i` (`i ≥ d`) makes the `i`-th dual
constraint tight and every positive `c_j` (`j ≥ 1`) makes the `j`-th Delsarte inequality tight. -/
theorem complementary_slackness_iff {n d : ℕ} {A c : Fin (n + 1) → ℝ} (hA : IsQuasicode n d A)
    (hc : IsDelsarteDualFeasible n d c) :
    primalObj A = dualObj n c ↔
      (∀ i : Fin (n + 1), d ≤ (i : ℕ) → 0 < A i →
        ∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) = 0) ∧
      (∀ j : Fin (n + 1), 1 ≤ (j : ℕ) → 0 < c j →
        ∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) = 0) := by
  have h1_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      0 ≤ (if d ≤ (i : ℕ) then
        A i * -(∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))
      else 0) := fun i _ ↦ by
    split_ifs with hid
    · exact mul_nonneg (hA.nonneg i) (neg_nonneg.mpr (hc.krawtchouk_sum_nonpos hid))
    · exact le_rfl
  have h2_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
      0 ≤ (if 1 ≤ (j : ℕ) then
        c j * (∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))
      else 0) := fun j _ ↦ by
    split_ifs with hj1
    · exact mul_nonneg (hc.nonneg j) (hA.krawtchouk_sum_nonneg j)
    · exact le_rfl
  have hS1 : 0 ≤ ∑ i : Fin (n + 1),
      if d ≤ (i : ℕ) then
        A i * -(∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))
      else 0 := Finset.sum_nonneg h1_nonneg
  have hS2 : 0 ≤ ∑ j : Fin (n + 1),
      if 1 ≤ (j : ℕ) then
        c j * (∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))
      else 0 := Finset.sum_nonneg h2_nonneg
  rw [eq_comm, ← sub_eq_zero, duality_gap_eq hA hc, add_eq_zero_iff_of_nonneg hS1 hS2,
    Finset.sum_eq_zero_iff_of_nonneg h1_nonneg, Finset.sum_eq_zero_iff_of_nonneg h2_nonneg]
  constructor
  · rintro ⟨h1z, h2z⟩
    refine ⟨fun i hid hAi ↦ ?_, fun j hj1 hcj ↦ ?_⟩
    · have hi := h1z i (Finset.mem_univ i)
      simp only [hid, ↓reduceIte, mul_eq_zero, neg_eq_zero] at hi
      exact hi.resolve_left hAi.ne'
    · have hj := h2z j (Finset.mem_univ j)
      simp only [hj1, ↓reduceIte, mul_eq_zero] at hj
      exact hj.resolve_left hcj.ne'
  · rintro ⟨hcsA, hcsc⟩
    refine ⟨fun i _ ↦ ?_, fun j _ ↦ ?_⟩
    · split_ifs with hid
      · rcases (hA.nonneg i).eq_or_lt with h0 | hpos
        · simp [← h0]
        · simp [hcsA i hid hpos]
      · rfl
    · split_ifs with hj1
      · rcases (hc.nonneg j).eq_or_lt with h0 | hpos
        · simp [← h0]
        · simp [hcsc j hj1 hpos]
      · rfl

/-- Primal optimality certified by matching any feasible dual objective value. -/
theorem isPrimalOptimal_of_dual {n d : ℕ} {A c : Fin (n + 1) → ℝ} (hA : IsQuasicode n d A)
    (hc : IsDelsarteDualFeasible n d c) (heq : primalObj A = dualObj n c) :
    IsPrimalOptimal n d A :=
  ⟨hA, fun _ hA' ↦ (weak_duality hA' hc).trans_eq heq.symm⟩

/-- Dual optimality certified by matching any feasible primal objective value. -/
theorem isDualOptimal_of_primal {n d : ℕ} {A c : Fin (n + 1) → ℝ} (hA : IsQuasicode n d A)
    (hc : IsDelsarteDualFeasible n d c) (heq : primalObj A = dualObj n c) :
    IsDualOptimal n d c :=
  ⟨hc, fun _ hc' ↦ heq.symm.trans_le (weak_duality hA hc')⟩

/-- Primal optimality certified by complementary slackness against a feasible dual `c`. -/
theorem isPrimalOptimal_of_complementary_slackness {n d : ℕ} {A c : Fin (n + 1) → ℝ}
    (hA : IsQuasicode n d A) (hc : IsDelsarteDualFeasible n d c)
    (hcsA : ∀ i : Fin (n + 1), d ≤ (i : ℕ) → 0 < A i →
      ∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) = 0)
    (hcsc : ∀ j : Fin (n + 1), 1 ≤ (j : ℕ) → 0 < c j →
      ∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) = 0) :
    IsPrimalOptimal n d A :=
  isPrimalOptimal_of_dual hA hc ((complementary_slackness_iff hA hc).mpr ⟨hcsA, hcsc⟩)

/-- Dual optimality certified by complementary slackness against a feasible primal `A`. -/
theorem isDualOptimal_of_complementary_slackness {n d : ℕ} {A c : Fin (n + 1) → ℝ}
    (hA : IsQuasicode n d A) (hc : IsDelsarteDualFeasible n d c)
    (hcsA : ∀ i : Fin (n + 1), d ≤ (i : ℕ) → 0 < A i →
      ∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) = 0)
    (hcsc : ∀ j : Fin (n + 1), 1 ≤ (j : ℕ) → 0 < c j →
      ∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) = 0) :
    IsDualOptimal n d c :=
  isDualOptimal_of_primal hA hc ((complementary_slackness_iff hA hc).mpr ⟨hcsA, hcsc⟩)

/-- **Strong duality and simultaneous attainment** for every `(n, d)` with `1 ≤ d ≤ n`:
via the inequality-form LP reduction to `LinearProgramming`, there exist primal optimal `A` and
dual optimal `c` with `primalObj A = dualObj n c`. -/
theorem exists_primalOptimal_and_dualOptimal {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    ∃ A c : Fin (n + 1) → ℝ,
      IsPrimalOptimal n d A ∧ IsDualOptimal n d c ∧ primalObj A = dualObj n c := by
  have hP : ∃ x, LinearProgramming.IsIneqPrimalFeasible (delsarteMatrix n d) (delsarteRhs n) x :=
    ⟨0, (isIneqPrimalFeasible_iff hd1 hdn 0).mpr (by
      have h0 := primal_feasible_zero n d
      convert h0 using 1
      ext i
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
      · have hi_eq : i = 0 := Fin.ext hi0
        simp [hi_eq]
      · have hi0' : (i : ℕ) ≠ 0 := hipos.ne'
        have hne : i ≠ 0 := by intro h; subst h; simp at hipos
        rw [extendTruncPrimal_def]
        dsimp only
        split_ifs <;> simp_all)⟩
  have hD : ∃ y, LinearProgramming.IsIneqDualFeasible (delsarteMatrix n d) (delsarteCost n d) y :=
    ⟨fun _ ↦ 1, (isIneqDualFeasible_iff hdn (fun _ ↦ 1)).mpr (by
      have h1 := dual_feasible_ones (n := n) hd1
      convert h1 using 1
      ext j
      refine Fin.cases (by simp) (fun j' ↦ by simp) j)⟩
  obtain ⟨x, y, hx, hy, heq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  refine ⟨extendTruncPrimal n d x, extendTruncDual n y, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact (isIneqPrimalFeasible_iff hd1 hdn x).mp hx.isIneqPrimalFeasible
  · intro A' hA'
    have htr := (isIneqPrimalFeasible_iff hd1 hdn (truncPrimal hdn A')).mpr (by
      rwa [extendTruncPrimal_truncPrimal hdn hA'.zero_eq
        (fun i hi1 hid ↦ hA'.eq_zero_of_lt hi1 hid)])
    have hle := hx.le_dotProduct htr
    rw [primalObj_extendTruncPrimal hd1 hdn x]
    have hA'obj : primalObj A' = 1 - delsarteCost n d ⬝ᵥ truncPrimal hdn A' := by
      rw [← primalObj_extendTruncPrimal hd1 hdn (truncPrimal hdn A'),
        extendTruncPrimal_truncPrimal hdn hA'.zero_eq
          (fun i hi1 hid ↦ hA'.eq_zero_of_lt hi1 hid)]
    rw [hA'obj]
    linarith
  · exact (isIneqDualFeasible_iff hdn y).mp hy.isIneqDualFeasible
  · intro c' hc'
    let y' : Fin n → ℝ := fun j ↦ c' j.succ
    have hc'ext : extendTruncDual n y' = c' := by
      ext j
      refine Fin.cases (by simp [hc'.zero_eq]) (fun j' ↦ by simp [y']) j
    have hy' : LinearProgramming.IsIneqDualFeasible (delsarteMatrix n d) (delsarteCost n d) y' :=
      (isIneqDualFeasible_iff hdn y').mpr (by simpa [hc'ext] using hc')
    have hle := hy.dotProduct_le hy'
    rw [dualObj_extendTruncDual, ← hc'ext, dualObj_extendTruncDual]
    linarith
  · rw [primalObj_extendTruncPrimal hd1 hdn x, dualObj_extendTruncDual, heq]

/-- Primal attainment for every `1 ≤ d ≤ n`. -/
theorem exists_primalOptimal {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    ∃ A : Fin (n + 1) → ℝ, IsPrimalOptimal n d A := by
  obtain ⟨A, _, hA, -, -⟩ := exists_primalOptimal_and_dualOptimal hd1 hdn
  exact ⟨A, hA⟩

/-- Dual attainment for every `1 ≤ d ≤ n`. -/
theorem exists_dualOptimal {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    ∃ c : Fin (n + 1) → ℝ, IsDualOptimal n d c := by
  obtain ⟨_, c, -, hc, -⟩ := exists_primalOptimal_and_dualOptimal hd1 hdn
  exact ⟨c, hc⟩

/-- Every primal optimal quasicode achieves `optimalValue n d`. -/
theorem IsPrimalOptimal.primalObj_eq_optimalValue {n d : ℕ} {A : Fin (n + 1) → ℝ}
    (hA : IsPrimalOptimal n d A) : primalObj A = optimalValue n d :=
  (show IsGreatest (primalObj '' {A' : Fin (n + 1) → ℝ | IsQuasicode n d A'}) (primalObj A) from
    ⟨⟨A, hA.isQuasicode, rfl⟩,
      by rintro _ ⟨A', hA', rfl⟩; exact hA.le_primalObj hA'⟩).csSup_eq.symm

/-- Every feasible quasicode has objective at most `optimalValue n d`. -/
theorem IsQuasicode.primalObj_le_optimalValue {n d : ℕ} {A : Fin (n + 1) → ℝ}
    (hA : IsQuasicode n d A) : primalObj A ≤ optimalValue n d :=
  le_csSup (bddAbove_primalObj n d) ⟨A, hA, rfl⟩

/-- Every feasible dual vector bounds `optimalValue n d` from above. -/
theorem optimalValue_le_dualObj {n d : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : IsDelsarteDualFeasible n d c) : optimalValue n d ≤ dualObj n c :=
  csSup_le ⟨1, ⟨fun i ↦ if i = 0 then 1 else 0, primal_feasible_zero n d,
    by simp [primalObj_def]⟩⟩ (by rintro _ ⟨A, hA, rfl⟩; exact weak_duality hA hc)

/-- For `1 ≤ d ≤ n`, every dual optimal vector achieves `optimalValue n d`. -/
theorem IsDualOptimal.dualObj_eq_optimalValue {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {c : Fin (n + 1) → ℝ} (hc : IsDualOptimal n d c) :
    dualObj n c = optimalValue n d := by
  obtain ⟨A, c₀, hA, hc₀, heq⟩ := exists_primalOptimal_and_dualOptimal hd1 hdn
  have h1 : dualObj n c ≤ dualObj n c₀ := hc.dualObj_le hc₀.isDelsarteDualFeasible
  have h2 : dualObj n c₀ ≤ dualObj n c := hc₀.dualObj_le hc.isDelsarteDualFeasible
  rw [le_antisymm h1 h2, ← heq, hA.primalObj_eq_optimalValue]

/-- Complementary slackness characterization of primal optimality against any dual optimum. -/
theorem isPrimalOptimal_iff_complementary_slackness {n d : ℕ} {A c : Fin (n + 1) → ℝ}
    (hA : IsQuasicode n d A) (hc : IsDualOptimal n d c) :
    IsPrimalOptimal n d A ↔
      (∀ i : Fin (n + 1), d ≤ (i : ℕ) → 0 < A i →
        ∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) = 0) ∧
      (∀ j : Fin (n + 1), 1 ≤ (j : ℕ) → 0 < c j →
        ∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) = 0) := by
  rw [← complementary_slackness_iff hA hc.isDelsarteDualFeasible]
  have hd1 : 1 ≤ d := hc.isDelsarteDualFeasible.one_le_dist
  constructor
  · intro hopt
    rw [hopt.primalObj_eq_optimalValue]
    by_cases hdn : d ≤ n
    · exact (hc.dualObj_eq_optimalValue hd1 hdn).symm
    · have hle : optimalValue n d ≤ dualObj n c := optimalValue_le_dualObj hc.isDelsarteDualFeasible
      have hc0 : IsDelsarteDualFeasible n d (fun i ↦ if i = 0 then (1 : ℝ) else 0) := by
        refine ⟨by simp, fun j ↦ by dsimp only; split_ifs <;> norm_num, fun i hi ↦ ?_⟩
        have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
        omega
      have hcd : dualObj n c ≤ dualObj n (fun i ↦ if i = 0 then (1 : ℝ) else 0) := hc.dualObj_le hc0
      have h0obj : dualObj n (fun i ↦ if i = 0 then (1 : ℝ) else 0) = 1 := by
        simp [dualObj_def]
      have h1opt : 1 ≤ optimalValue n d := by
        simpa [primalObj_def] using (primal_feasible_zero n d).primalObj_le_optimalValue
      linarith
  · exact isPrimalOptimal_of_dual hA hc.isDelsarteDualFeasible

/-- For `1 ≤ d ≤ n`, `optimalValue n d` equals the infimum of dual feasible objective values. -/
theorem optimalValue_eq_sInf_dualObj {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    optimalValue n d =
      sInf (dualObj n '' {c : Fin (n + 1) → ℝ | IsDelsarteDualFeasible n d c}) := by
  obtain ⟨A, c, hA, hc, heq⟩ := exists_primalOptimal_and_dualOptimal hd1 hdn
  have hleast :
      IsLeast (dualObj n '' {c' : Fin (n + 1) → ℝ | IsDelsarteDualFeasible n d c'})
        (dualObj n c) :=
    ⟨⟨c, hc.isDelsarteDualFeasible, rfl⟩,
      by rintro _ ⟨c', hc', rfl⟩; exact hc.dualObj_le hc'⟩
  rw [← hA.primalObj_eq_optimalValue, heq, hleast.csInf_eq]

/-- Every Delsarte LP has optimal value at least `1` (attained by the trivial quasicode). -/
theorem one_le_optimalValue (n d : ℕ) : 1 ≤ optimalValue n d := by
  have h := (primal_feasible_zero n d).primalObj_le_optimalValue
  simpa [primalObj_def] using h

end Duality

/-! ### Code Distance Distribution and Binary Codes (`TauCeti.codeDistCount`) -/

section CodeBridge

/-- Normalized distance distribution `A_i = |B|⁻¹ |{(x, y) ∈ B² : dist(x, y) = i}|` of a finite
code `B ⊆ ι → α`. Requires `B.Nonempty` in downstream feasibility theorems to avoid division by
zero. -/
noncomputable def codeDistDist {ι α : Type*} [Fintype ι] [DecidableEq α]
    (B : Finset (ι → α)) (i : Fin (Fintype.card ι + 1)) : ℝ :=
  (TauCeti.codeDistCount B (i : ℕ) : ℝ) / (B.card : ℝ)

lemma codeDistDist_def {ι α : Type*} [Fintype ι] [DecidableEq α]
    (B : Finset (ι → α)) (i : Fin (Fintype.card ι + 1)) :
    codeDistDist B i = (TauCeti.codeDistCount B (i : ℕ) : ℝ) / (B.card : ℝ) := by rfl

@[grind =]
lemma codeDistDist_apply {ι α : Type*} [Fintype ι] [DecidableEq α]
    (B : Finset (ι → α)) (i : Fin (Fintype.card ι + 1)) :
    codeDistDist B i = (TauCeti.codeDistCount B (i : ℕ) : ℝ) / (B.card : ℝ) := by rfl

@[simp]
theorem codeDistDist_zero {ι α : Type*} [Fintype ι] [DecidableEq α]
    {B : Finset (ι → α)} (hB : B.Nonempty) : codeDistDist B 0 = 1 := by
  rw [codeDistDist_apply, Fin.val_zero, TauCeti.codeDistCount_zero]
  exact div_self (Nat.cast_ne_zero.mpr hB.card_pos.ne')

theorem primalObj_codeDistDist {ι α : Type*} [Fintype ι] [DecidableEq α]
    {B : Finset (ι → α)} (hB : B.Nonempty) :
    primalObj (codeDistDist B) = (B.card : ℝ) := by
  rw [primalObj_def]
  simp_rw [codeDistDist_apply, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range,
    TauCeti.sum_codeDistCount_eq_sq]
  have hpos : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
  push_cast
  field_simp [hpos]

/-- Support `S = {i > 0 | A_i > 0}` of the normalized distance distribution `codeDistDist B` of a
nonempty code `B`: `i` belongs to `quasicodeSupport (codeDistDist B)` iff `0 < i` and `i` is
realized as `hammingDist x y` for some `x, y ∈ B`. -/
theorem mem_quasicodeSupport_codeDistDist {ι α : Type*} [Fintype ι] [DecidableEq α]
    {B : Finset (ι → α)} (hB : B.Nonempty) (i : ℕ) :
    i ∈ quasicodeSupport (codeDistDist B) ↔
      0 < i ∧ ∃ x ∈ B, ∃ y ∈ B, hammingDist x y = i := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  rw [mem_quasicodeSupport]
  constructor
  · rintro ⟨hi0, hi, hpos⟩
    rw [codeDistDist_apply, div_pos_iff_of_pos_right hBpos, Nat.cast_pos,
      TauCeti.codeDistCount_def, Finset.card_pos] at hpos
    rcases hpos with ⟨⟨x, y⟩, hmem⟩
    rcases Finset.mem_filter.mp hmem with ⟨hprod, hdist⟩
    rcases Finset.mem_product.mp hprod with ⟨hx, hy⟩
    exact ⟨hi0, x, hx, y, hy, hdist⟩
  · rintro ⟨hi0, x, hx, y, hy, hdist⟩
    have hi : i ≤ Fintype.card ι := hdist ▸ hammingDist_le_card_fintype
    refine ⟨hi0, hi, ?_⟩
    rw [codeDistDist_apply, div_pos_iff_of_pos_right hBpos, Nat.cast_pos,
      TauCeti.codeDistCount_def, Finset.card_pos]
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hdist⟩⟩

/-- Every nonempty binary code `B ⊆ ι → α` (`|α| = 2`) with pairwise distinct-codeword distances at
least `d` yields a primal feasible quasicode `codeDistDist B` for `(Fintype.card ι, d)`. -/
theorem codeDistDist_isQuasicode {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {B : Finset (ι → α)} (hB : B.Nonempty) {d : ℕ}
    (hd : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → d ≤ hammingDist x y) :
    IsQuasicode (Fintype.card ι) d (codeDistDist B) := by
  refine ⟨codeDistDist_zero hB, fun i ↦ by rw [codeDistDist_apply]; positivity, ?_, ?_⟩
  · intro i hi1 hid
    rw [codeDistDist_apply]
    have hzero : TauCeti.codeDistCount B (i : ℕ) = 0 := by
      rw [TauCeti.codeDistCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hxy hdist
      rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
      have hne : p.1 ≠ p.2 := by
        intro h
        rw [h, hammingDist_self] at hdist
        omega
      have hle := hd p.1 hx p.2 hy hne
      omega
    simp [hzero]
  · intro j _
    have hpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
    have hdel := TauCeti.sum_codeDistCount_mul_krawtchouk_nonneg B (j : ℕ)
    rw [hα] at hdel
    have hR : (0 : ℝ) ≤ ((∑ i ∈ Finset.range (Fintype.card ι + 1),
        (TauCeti.codeDistCount B i : ℤ) * TauCeti.krawtchouk 2 (Fintype.card ι) (j : ℕ) i :
          ℤ) : ℝ) := Int.cast_nonneg_iff.mpr hdel
    push_cast at hR
    rw [← Fin.sum_univ_eq_sum_range] at hR
    have hdiv :
        ∑ i : Fin (Fintype.card ι + 1),
          codeDistDist B i * (TauCeti.krawtchouk 2 (Fintype.card ι) (j : ℕ) (i : ℕ) : ℝ) =
          (∑ i : Fin (Fintype.card ι + 1),
            (TauCeti.codeDistCount B (i : ℕ) : ℝ) *
              (TauCeti.krawtchouk 2 (Fintype.card ι) (j : ℕ) (i : ℕ) : ℝ)) / (B.card : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [codeDistDist_apply, div_mul_eq_mul_div]
    rw [hdiv]
    exact div_nonneg hR hpos.le

/-- `Set.hammingMinDist` formulation of `codeDistDist_isQuasicode` for codes with at least two
codewords. -/
theorem codeDistDist_isQuasicode_of_hammingMinDist {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (hα : Fintype.card α = 2) {B : Finset (ι → α)}
    (hB : (B : Set (ι → α)).Nontrivial) {d : ℕ}
    (hd : d ≤ (B : Set (ι → α)).hammingMinDist) :
    IsQuasicode (Fintype.card ι) d (codeDistDist B) :=
  codeDistDist_isQuasicode hα
    (let ⟨x, hx, _⟩ := hB; ⟨x, hx⟩)
    ((Set.le_hammingMinDist_iff hB).mp hd)

/-- **Delsarte LP upper bound on binary code size**: any nonempty binary code `B ⊆ ι → α` whose
distinct codewords are at Hamming distance at least `d` has cardinality at most
`optimalValue (Fintype.card ι) d`. -/
theorem code_card_le_optimalValue {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {B : Finset (ι → α)} (hB : B.Nonempty) {d : ℕ}
    (hd : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → d ≤ hammingDist x y) :
    (B.card : ℝ) ≤ optimalValue (Fintype.card ι) d := by
  rw [← primalObj_codeDistDist hB]
  exact (codeDistDist_isQuasicode hα hB hd).primalObj_le_optimalValue

/-- `Set.hammingMinDist` version of `code_card_le_optimalValue` for any nontrivial binary code
set `C : Set (ι → α)`. -/
theorem natCard_le_optimalValue_of_hammingMinDist {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (hα : Fintype.card α = 2) {C : Set (ι → α)} (hC : C.Nontrivial) {d : ℕ}
    (hd : d ≤ C.hammingMinDist) :
    (Nat.card C : ℝ) ≤ optimalValue (Fintype.card ι) d := by
  classical
  let B : Finset (ι → α) := C.toFinset
  have hB_eq : (B : Set (ι → α)) = C := Set.coe_toFinset C
  have hB : (B : Set (ι → α)).Nontrivial := by simpa [hB_eq] using hC
  have hcard : B.card = Nat.card C := by
    dsimp only [B]
    rw [Set.toFinset_card, Nat.card_eq_fintype_card]
  rw [← hcard]
  exact code_card_le_optimalValue hα
    (let ⟨x, hx, _⟩ := hB; ⟨x, hx⟩)
    ((Set.le_hammingMinDist_iff hB).mp (by simpa [hB_eq] using hd))

/-- For an additive subgroup code `E : AddSubgroup (ι → α)` enumerated by a finite set `B`, the
normalized distance distribution equals its weight distribution (`B.filter (hammingNorm · = k)`). -/
theorem codeDistDist_addSubgroup_eq_card {ι α : Type*} [Fintype ι] [AddCommGroup α]
    [DecidableEq α] (E : AddSubgroup (ι → α)) {B : Finset (ι → α)}
    (hBE : ∀ x, x ∈ B ↔ x ∈ E) (k : Fin (Fintype.card ι + 1)) :
    codeDistDist B k = ((B.filter fun w ↦ hammingNorm w = (k : ℕ)).card : ℝ) := by
  have hBne : B.Nonempty := ⟨0, (hBE 0).mpr E.zero_mem⟩
  have hBpos : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBne.card_pos.ne'
  have hcnt :
      TauCeti.codeDistCount B (k : ℕ) =
        B.card * (B.filter fun w ↦ hammingNorm w = (k : ℕ)).card := by
    rw [TauCeti.codeDistCount_def, ← Finset.card_product]
    refine Finset.card_bij (fun p _ ↦ (p.1, -p.1 + p.2)) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ heq ↦ ?_) (fun q hq ↦ ?_)
    · rcases Finset.mem_filter.mp hp with ⟨hprod, hdist⟩
      rcases Finset.mem_product.mp hprod with ⟨hx, hy⟩
      have hxE : p.1 ∈ E := (hBE p.1).mp hx
      have hyE : p.2 ∈ E := (hBE p.2).mp hy
      have hwE : -p.1 + p.2 ∈ E := E.add_mem (E.neg_mem hxE) hyE
      refine Finset.mem_product.mpr ⟨hx, Finset.mem_filter.mpr ⟨(hBE _).mpr hwE, ?_⟩⟩
      dsimp only
      rw [← hammingDist_eq_hammingNorm]
      exact hdist
    · rcases Prod.ext_iff.mp heq with ⟨hf, hs⟩
      dsimp only at hf hs
      have hy : p₁.2 = p₂.2 := by
        calc
          p₁.2 = p₁.1 + (-p₁.1 + p₁.2) := by abel
          _ = p₂.1 + (-p₁.1 + p₁.2) := by rw [hf]
          _ = p₂.1 + (-p₂.1 + p₂.2) := by rw [hs]
          _ = p₂.2 := by abel
      exact Prod.ext hf hy
    · rcases Finset.mem_product.mp hq with ⟨hx, hwf⟩
      rcases Finset.mem_filter.mp hwf with ⟨hw, hnorm⟩
      have hxE : q.1 ∈ E := (hBE q.1).mp hx
      have hwE : q.2 ∈ E := (hBE q.2).mp hw
      have hyE : q.1 + q.2 ∈ E := E.add_mem hxE hwE
      refine ⟨(q.1, q.1 + q.2), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx, (hBE _).mpr hyE⟩, ?_⟩, ?_⟩
      · dsimp only
        rw [hammingDist_eq_hammingNorm, neg_add_cancel_left]
        exact hnorm
      · exact Prod.ext rfl (neg_add_cancel_left q.1 q.2)
  rw [codeDistDist_apply, hcnt]
  push_cast
  field_simp [hBpos]

end CodeBridge

/-! ### Non-Vacuity Benchmarks on Genuine Binary Codes -/

section Benchmarks

/-- The binary repetition code of length `3` over `ZMod 2`. -/
@[expose]
def repCode3 : Finset (Fin 3 → ZMod 2) :=
  {fun _ ↦ 0, fun _ ↦ 1}

/-- Cardinality of the length-`3` binary repetition code `repCode3`. -/
theorem repCode3_card : repCode3.card = 2 := by decide

/-- The single-parity-check even-weight code of length `3` over `ZMod 2`. -/
@[expose]
def evenCode3 : Finset (Fin 3 → ZMod 2) :=
  Finset.univ.filter fun w : Fin 3 → ZMod 2 ↦ Even (hammingNorm w)

/-- Cardinality of the length-`3` single-parity-check code `evenCode3`. -/
theorem evenCode3_card : evenCode3.card = 4 := by decide

private lemma repCode3_nonempty : repCode3.Nonempty := ⟨fun _ ↦ 0, by simp [repCode3]⟩

private lemma evenCode3_nonempty : evenCode3.Nonempty :=
  ⟨fun _ ↦ 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩

/-- Positive and negative benchmarks on `Fin 3 → ZMod 2`: the `(3, 3)` repetition code attains
`optimalValue 3 3 = 2` (and is not even, nor `(3, 4)`-feasible), the `(3, 2)` single-parity-check
code is an even quasicode, and the dual certificate `c₃ = (1, 0, 0, 1)` is feasible for `(3, 3)`
while violating `(3, 2)`. -/
theorem exists_delsarteLP_benchmarks_fin3 :
    IsQuasicode 3 3 (codeDistDist repCode3) ∧
      ¬ IsEvenQuasicode (codeDistDist repCode3) ∧
      ¬ IsQuasicode 3 4 (codeDistDist repCode3) ∧
      IsQuasicode 3 2 (codeDistDist evenCode3) ∧
      IsEvenQuasicode (codeDistDist evenCode3) ∧
      IsDelsarteDualFeasible 3 3 (fun j : Fin 4 ↦ if (j : ℕ) = 0 ∨ (j : ℕ) = 3 then 1 else 0) ∧
      ¬ IsDelsarteDualFeasible 3 2 (fun j : Fin 4 ↦ if (j : ℕ) = 0 ∨ (j : ℕ) = 3 then 1 else 0) ∧
      optimalValue 3 3 = 2 := by
  let c3 : Fin 4 → ℝ := fun j ↦ if (j : ℕ) = 0 ∨ (j : ℕ) = 3 then 1 else 0
  have hc3 : IsDelsarteDualFeasible 3 3 c3 := by
    refine ⟨by simp [c3], fun j ↦ by dsimp only [c3]; split_ifs <;> norm_num, fun i hi ↦ ?_⟩
    fin_cases i
    · simp at hi
    · simp at hi
    · simp at hi
    · change ∑ j : Fin 4, c3 j * (TauCeti.krawtchouk 2 3 (j : ℕ) 3 : ℝ) ≤ 0
      dsimp only [c3]
      norm_num [Fin.sum_univ_four, TauCeti.krawtchouk_def, Finset.sum_range_succ]
  have hrep3 : IsQuasicode 3 3 (codeDistDist repCode3) := by
    refine codeDistDist_isQuasicode (α := ZMod 2) (by decide) repCode3_nonempty ?_
    intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with rfl | hx' <;>
      rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp hy']
      decide
    · rw [Finset.mem_singleton.mp hx']
      decide
    · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy'] at hne
      exact absurd rfl hne
  have heven3 : IsQuasicode 3 2 (codeDistDist evenCode3) := by
    refine codeDistDist_isQuasicode (α := ZMod 2) (by decide) evenCode3_nonempty ?_
    decide
  have heven3_even : IsEvenQuasicode (codeDistDist evenCode3) := by
    refine (isEvenQuasicode_iff_odd_eq_zero heven3.nonneg).mpr fun i hodd ↦ ?_
    have h1 : TauCeti.codeDistCount evenCode3 1 = 0 := by decide
    have h3 : TauCeti.codeDistCount evenCode3 3 = 0 := by decide
    fin_cases i
    · simp at hodd
    · dsimp only [codeDistDist]; simp [h1]
    · exact absurd hodd (by decide)
    · dsimp only [codeDistDist]; simp [h3]
  have hcard : repCode3.card = 2 := by decide
  have hdist3 : TauCeti.codeDistCount repCode3 3 = 2 := by decide
  have hobj2 : @primalObj 3 (codeDistDist repCode3) = 2 := by
    have h := primalObj_codeDistDist repCode3_nonempty
    rw [hcard] at h
    exact h.trans (by norm_num)
  have hc3_obj : dualObj 3 c3 = 2 := by
    dsimp only [c3, dualObj]
    norm_num [Fin.sum_univ_succ]
  have hopt_val : optimalValue 3 3 = 2 := by
    have hopt := isPrimalOptimal_of_dual (n := 3) hrep3 hc3 (hobj2.trans hc3_obj.symm)
    have hval := hopt.primalObj_eq_optimalValue
    exact hval.symm.trans hobj2
  refine ⟨hrep3, ?_, ?_, heven3, heven3_even, hc3, ?_, hopt_val⟩
  · intro hev
    have hmem : (3 : ℕ) ∈ quasicodeSupport (codeDistDist repCode3) := by
      refine (val_mem_quasicodeSupport (n := 3) (i := 3)).mpr ⟨by decide, ?_⟩
      dsimp only [codeDistDist]
      simp [hdist3, hcard]
    exact absurd (hev 3 hmem) (by decide)
  · intro h4
    have hz := h4.eq_zero_of_lt (i := 3) (by decide) (by decide)
    dsimp only [codeDistDist] at hz
    simp [hdist3, hcard] at hz
  · intro hc2
    have h2 := hc2.krawtchouk_sum_nonpos (i := 2) (by decide)
    change (∑ j : Fin 4, c3 j * (TauCeti.krawtchouk 2 3 (j : ℕ) 2 : ℝ)) ≤ 0 at h2
    dsimp only [c3] at h2
    norm_num [Fin.sum_univ_four, TauCeti.krawtchouk_def, Finset.sum_range_succ] at h2
    have hch : Nat.choose 1 3 = 0 := by decide
    rw [hch] at h2
    linarith

end Benchmarks

end Papers.arxiv_2204_06090
