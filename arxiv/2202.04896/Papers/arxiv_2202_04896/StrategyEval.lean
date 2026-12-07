module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gora Adj, Jesús-Javier Chi-Domínguez,
   Víctor Mateu, Francisco Rodríguez-Henríquez, "Faulty isogenies: a new kind of leakage",
   arXiv:2202.04896v2, https://arxiv.org/abs/2202.04896. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04896.Montgomery3Isogeny
public import Papers.arxiv_2202_04896.ProjectiveInvariant
public import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.DiffAdd
public import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.Double
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Ring

/-!
# Stack-Based $3^{e_3}$-Isogeny Strategy Evaluation (`alg:strategy:eval3`) and Fault Injection

This module formalizes Algorithm 1 (`alg:strategy:eval3`, `analysis.tex:119-152`), the stack-based
strategy evaluation for computing $3^{e_3}$-isogenies in Montgomery $x$-only coordinates (`xtpl`,
`xtple`, `xisog3`, `xeval3`), together with the projective imaginary-part zeroing fault injection
at iteration `i` (`analysis.tex:105-117, 399-405`).

## Main declarations

* `xtplPair`, `xtplePair`: projective Montgomery $x$-only point tripling `xtpl` and iterated
  tripling `xtple`, built from `TauCeti.Montgomery.double` and `TauCeti.Montgomery.diffAdd`.
* `xtplPair_coordinates`, `xtplPair_z_eq_zero_iff`, `xtplPair_some_z_eq_zero_iff`,
  `xtplePair_coordinates`: correctness on `TauCeti.Montgomery.model A 1`.
* `xeval3Pair`, `xeval3Pair_eq`: projective Montgomery $3$-isogeny evaluation matching `xeval3`.
* `isOrder3Pair`, `strategyWhile`, `StrategyState`, `strategyEval3`, `faultyStrategyEval3`,
  `strategyStepCoeff`: stack-based strategy evaluation (`alg:strategy:eval3`) and fault-injected
  execution zeroing the imaginary parts of the $(i+1)$-th projective Montgomery $A$-coefficient.
* `faultyStrategyEval3_eq_strategyEval3_of_isBaseField`,
  `faultyStrategyEval3_step_ne_of_not_isBaseField`: exact invariance of the full strategy
  evaluation (and final curve $E_{e_3}$) when $A_{i+1} \in \mathbb{F}_p$ (via Lemma 1), and strict
  perturbation of the $(i+1)$-th curve coefficient when $A_{i+1} \notin \mathbb{F}_p$.
* `sidh_p71_strategy_eval_witness`: concrete $e_3 = 2$ strategy-evaluation witness over
  $\mathbb{F}_{71^2}$.
-/

public section

namespace Papers.arxiv_2202_04896

open WeierstrassCurve TauCeti.Montgomery QuadraticAlgebra

/-! ### Projective $x$-only Montgomery tripling (`xtpl`, `xtple`) and `xeval3Pair` -/

section XOnlyTripling

section CommRingTripling

variable {L : Type*} [CommRing L]

/-- Projective Montgomery `x`-only tripling `xtpl(P, A)` on `y² = x³ + A x² + x`, defined as
`[2]P + P` via `TauCeti.Montgomery.double` (with `N = A + 2, D = 4`) and
`TauCeti.Montgomery.diffAdd` (using `[2]P - P = P`). -/
@[nolint defsWithUnderscore]
def xtplPair (A : L) (P : Pair L) : Pair L :=
  diffAdd (double (A + 2) 4 P) P P

/-- Unfolding lemma for `xtplPair`. -/
theorem xtplPair_def (A : L) (P : Pair L) :
    xtplPair A P = diffAdd (double (A + 2) 4 P) P P := by
  rfl

/-- Expanded `x`-coordinate formula for `xtplPair`. -/
theorem xtplPair_x (A : L) (P : Pair L) :
    (xtplPair A P).x = 4 * P.z *
      ((4 * (P.x ^ 2 - P.z ^ 2) ^ 2) * P.x -
        (((P.x + P.z) ^ 2 - (P.x - P.z) ^ 2) *
          (4 * (P.x - P.z) ^ 2 + (A + 2) * ((P.x + P.z) ^ 2 - (P.x - P.z) ^ 2))) * P.z) ^ 2 := by
  rw [xtplPair_def, diffAdd_x, double_x, double_z]

/-- Expanded `z`-coordinate formula for `xtplPair`. -/
theorem xtplPair_z (A : L) (P : Pair L) :
    (xtplPair A P).z = 4 * P.x *
      ((4 * (P.x ^ 2 - P.z ^ 2) ^ 2) * P.z -
        (((P.x + P.z) ^ 2 - (P.x - P.z) ^ 2) *
          (4 * (P.x - P.z) ^ 2 + (A + 2) * ((P.x + P.z) ^ 2 - (P.x - P.z) ^ 2))) * P.x) ^ 2 := by
  rw [xtplPair_def, diffAdd_z, Pair.cross_def, double_x, double_z]
  ring

/-- Iterated projective Montgomery `x`-only tripling `xtple(P, A, s)` (`preliminaries.tex:65`,
`analysis.tex:134`). -/
@[nolint defsWithUnderscore]
def xtplePair (A : L) (P : Pair L) (s : ℕ) : Pair L :=
  (xtplPair A)^[s] P

/-- Unfolding lemma for `xtplePair`. -/
theorem xtplePair_def (A : L) (P : Pair L) (s : ℕ) :
    xtplePair A P s = (xtplPair A)^[s] P := by
  rfl

@[simp]
theorem xtplePair_zero (A : L) (P : Pair L) : xtplePair A P 0 = P := by
  rfl

@[simp]
theorem xtplePair_succ (A : L) (P : Pair L) (s : ℕ) :
    xtplePair A P (s + 1) = xtplPair A (xtplePair A P s) := by
  rw [xtplePair_def, Function.iterate_succ_apply', xtplePair_def]

/-- Projective `Pair` version of `xeval3` (`preliminaries.tex:81`, `analysis.tex:142`):
sends `(X : Z)` to `(X · (X·x_K - Z)², Z · (X - x_K·Z)²)`. -/
@[nolint defsWithUnderscore]
def xeval3Pair (xK : L) (P : Pair L) : Pair L :=
  ⟨P.x * (P.x * xK - P.z) ^ 2, P.z * (P.x - xK * P.z) ^ 2⟩

/-- Unfolding lemma for `xeval3Pair`. -/
theorem xeval3Pair_def (xK : L) (P : Pair L) :
    xeval3Pair xK P = ⟨P.x * (P.x * xK - P.z) ^ 2, P.z * (P.x - xK * P.z) ^ 2⟩ := by
  rfl

end CommRingTripling

section FieldTripling

variable {L : Type*} [Field L]

/-- For an affine pair `⟨x, 1⟩` over a field with `2 ≠ 0`, `(xtplPair A ⟨x, 1⟩).z = 0` iff
`x = 0` or `threeTorsionEval A x = 0` (i.e. `x` is a 3-torsion or distinguished 2-torsion
`x`-coordinate). -/
theorem xtplPair_some_z_eq_zero_iff (h2 : (2 : L) ≠ 0) (A x : L) :
    (xtplPair A ⟨x, 1⟩).z = 0 ↔ x = 0 ∨ threeTorsionEval A x = 0 := by
  rw [xtplPair_def, diffAdd_z]
  have hcross : (double (A + 2) 4 ⟨x, 1⟩).cross ⟨x, 1⟩ = -4 * threeTorsionEval A x := by
    rw [Pair.cross_def, double_x, double_z_of_relation (A := A) (N := A + 2) (D := 4) (by ring),
      threeTorsionEval_def]
    ring
  rw [hcross]
  have h64 : (64 : L) ≠ 0 := by
    have : (64 : L) = 2 ^ 6 := by norm_num
    rw [this]
    exact pow_ne_zero 6 h2
  have hcalc : 4 * x * (-4 * threeTorsionEval A x) ^ 2 =
      64 * (x * threeTorsionEval A x ^ 2) := by ring
  rw [hcalc, mul_eq_zero, or_iff_right_of_imp (fun h ↦ absurd h h64), mul_eq_zero,
    sq_eq_zero_iff]

/-- On `P.z ≠ 0` with `P.x / P.z ≠ xK`, `xeval3Pair xK P` has nonzero `z` and affine ratio
equal to `xeval3 xK (P.x / P.z)`. -/
theorem xeval3Pair_eq {xK : L} {P : Pair L} (hz : P.z ≠ 0) (hx : P.x / P.z ≠ xK) :
    (xeval3Pair xK P).z ≠ 0 ∧
      (xeval3Pair xK P).x / (xeval3Pair xK P).z = xeval3 xK (P.x / P.z) := by
  rw [xeval3Pair_def, xeval3_def]
  have hsub : P.x - xK * P.z ≠ 0 := by
    intro h0
    apply hx
    rw [div_eq_iff hz]
    linear_combination h0
  have hz' : P.z * (P.x - xK * P.z) ^ 2 ≠ 0 :=
    mul_ne_zero hz (pow_ne_zero 2 hsub)
  refine ⟨hz', ?_⟩
  have hxsub : P.x / P.z - xK ≠ 0 := sub_ne_zero.mpr hx
  field_simp [hz, hsub, hxsub]

variable [DecidableEq L]

/-- **Correctness of projective Montgomery tripling `xtplPair`** on native points of
`model A 1`: if `S` is a nonzero projective representative of `P` with `P ≠ 0` and
`P ≠ twoTorsionPoint A one_ne_zero`, then `xtplPair A S` is nonzero and represents `(3 : ℕ) • P`.
-/
theorem xtplPair_coordinates (h2 : (2 : L) ≠ 0) {A : L} {P : (model A 1).toAffine.Point}
    {S : Pair L} (hS : S ≠ 0) (hSP : S.cross (coordinates A 1 P) = 0)
    (hP0 : P ≠ 0) (hP2 : P ≠ twoTorsionPoint A one_ne_zero) :
    xtplPair A S ≠ 0 ∧ (xtplPair A S).cross (coordinates A 1 ((3 : ℕ) • P)) = 0 := by
  have h4 : (4 : L) ≠ 0 := by
    have : (4 : L) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  obtain ⟨hdbl_ne, hdbl_cross⟩ :=
    double_coordinates_of_cross_eq_zero h4 (A := A) (N := A + 2) (D := 4) (by ring) hS hSP
  have hdiff_eq : (P + P) - P = P := by abel
  have hsum_eq : (P + P) + P = (3 : ℕ) • P := by
    calc (P + P) + P = 1 • P + 1 • P + 1 • P := by simp only [one_nsmul]
      _ = (1 + 1 + 1) • P := by rw [← add_nsmul, ← add_nsmul]
      _ = (3 : ℕ) • P := rfl
  have hne : diffAdd (double (A + 2) 4 S) S S ≠ 0 := by
    rw [diffAdd_ne_zero_iff_of_cross_eq_zero h2 one_ne_zero hdbl_ne hS hS hdbl_cross hSP
      (by rw [hdiff_eq]; exact hSP), hdiff_eq]
    exact ⟨hP0, hP2⟩
  have hcross :
      (diffAdd (double (A + 2) 4 S) S S).cross (coordinates A 1 ((3 : ℕ) • P)) = 0 := by
    rw [← hsum_eq]
    exact diffAdd_cross_eq_zero_of_cross_eq_zero hdbl_cross hSP (by rw [hdiff_eq]; exact hSP)
  exact ⟨hne, hcross⟩

/-- For any nonzero non-two-torsion point `P` represented by `S`, `(xtplPair A S).z = 0` holds
if and only if `(3 : ℕ) • P = 0` (i.e. `xtpl(P, A) = 𝒪`). -/
theorem xtplPair_z_eq_zero_iff (h2 : (2 : L) ≠ 0) {A : L} {P : (model A 1).toAffine.Point}
    {S : Pair L} (hS : S ≠ 0) (hSP : S.cross (coordinates A 1 P) = 0)
    (hP0 : P ≠ 0) (hP2 : P ≠ twoTorsionPoint A one_ne_zero) :
    (xtplPair A S).z = 0 ↔ (3 : ℕ) • P = 0 := by
  obtain ⟨hne, hcross⟩ := xtplPair_coordinates h2 hS hSP hP0 hP2
  rw [Pair.cross_def] at hcross
  constructor
  · intro hz
    by_contra h3P
    have hcz : (coordinates A 1 ((3 : ℕ) • P)).z = 1 := by
      have hns := Affine.Point.nonsingular_coords h3P
      rw [← Affine.Point.some_coords h3P, coordinates_some]
    rw [hz, hcz, mul_one, mul_zero, sub_zero] at hcross
    exact hne (Pair.ext hcross hz)
  · intro h3P
    rw [h3P, coordinates_zero] at hcross
    simpa using hcross

private lemma not_twoTorsion_of_three_pow_nsmul_eq_zero {A : L}
    {Q : (model A 1).toAffine.Point} {k : ℕ} (hk : (3 ^ k) • Q = 0) :
    Q ≠ twoTorsionPoint A one_ne_zero := by
  intro hQ
  rw [hQ] at hk
  have hcoord := congr_arg (coordinates A 1) hk
  rw [coordinates_nsmul_twoTorsionPoint (hB := one_ne_zero) (3 ^ k), coordinates_zero] at hcoord
  have hmod : (3 ^ k) % 2 = 1 := by
    have : 3 ^ k % 2 = (3 % 2) ^ k % 2 := Nat.pow_mod 3 k 2
    norm_num at this
    exact this
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at hcoord
  have h01 : (0 : L) = 1 := congr_arg Pair.x hcoord
  exact one_ne_zero h01.symm

/-- **Correctness of iterated Montgomery tripling `xtplePair`**: if `P` has exact order `3^m`
and `s ≤ m`, then `xtplePair A S s` is nonzero and represents `(3^s) • P`. -/
theorem xtplePair_coordinates (h2 : (2 : L) ≠ 0) {A : L} {P : (model A 1).toAffine.Point}
    {S : Pair L} (hS : S ≠ 0) (hSP : S.cross (coordinates A 1 P) = 0)
    {m s : ℕ} (hord : addOrderOf P = 3 ^ m) (hs : s ≤ m) :
    xtplePair A S s ≠ 0 ∧ (xtplePair A S s).cross (coordinates A 1 ((3 ^ s) • P)) = 0 := by
  induction s with
  | zero =>
    simpa using ⟨hS, hSP⟩
  | succ k ih =>
    have hk_le : k ≤ m := Nat.le_of_succ_le hs
    obtain ⟨hSk_ne, hSk_cross⟩ := ih hk_le
    have hPk0 : (3 ^ k) • P ≠ 0 := by
      intro h0
      have hdvd : 3 ^ m ∣ 3 ^ k := hord ▸ addOrderOf_dvd_of_nsmul_eq_zero h0
      have hle : 3 ^ m ≤ 3 ^ k := Nat.le_of_dvd (pow_pos (by decide) k) hdvd
      have hm_le : m ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hle
      omega
    have hPk_ord : (3 ^ (m - k)) • ((3 ^ k) • P) = 0 := by
      rw [← mul_nsmul', ← pow_add, Nat.sub_add_cancel hk_le, ← hord, addOrderOf_nsmul_eq_zero]
    have hPk2 : (3 ^ k) • P ≠ twoTorsionPoint A one_ne_zero :=
      not_twoTorsion_of_three_pow_nsmul_eq_zero hPk_ord
    obtain ⟨hne, hcross⟩ := xtplPair_coordinates h2 hSk_ne hSk_cross hPk0 hPk2
    have hpow : (3 : ℕ) • ((3 ^ k) • P) = (3 ^ (k + 1)) • P := by
      rw [← mul_nsmul', pow_succ']
    rw [xtplePair_succ]
    rw [hpow] at hcross
    exact ⟨hne, hcross⟩

end FieldTripling

end XOnlyTripling

/-! ### Stack-Based Strategy Evaluation (`alg:strategy:eval3`) & Fault Injection -/

section StrategyEvaluation

variable {L : Type*} [Field L] [DecidableEq L]

/-- Order-3 test for line 4 (`alg:strategy:while:in3`) of `alg:strategy:eval3` (and
`experiments.tex:9-10`): `R` is an order-3 point iff `R.z ≠ 0` and `xtpl(R, A) = 𝒪`. -/
@[nolint defsWithUnderscore]
def isOrder3Pair (A : L) (R : Pair L) : Bool :=
  decide (R.z ≠ 0 ∧ (xtplPair A R).z = 0)

/-- Unfolding lemma for `isOrder3Pair`. -/
theorem isOrder3Pair_def (A : L) (R : Pair L) :
    isOrder3Pair A R = decide (R.z ≠ 0 ∧ (xtplPair A R).z = 0) := by
  rfl

/-- Inner `while` loop of `alg:strategy:eval3` (lines 4–8, `analysis.tex:131-138`): while `R` is
not an order-3 point, push `R` onto the stack `K`, set `R ← xtple(R, A, S k)`, and increment
`k`. Parameterized by `fuel` for structural termination. -/
@[nolint defsWithUnderscore]
def strategyWhile (S : ℕ → ℕ) (A : L) :
    ℕ → Pair L → List (Pair L) → ℕ → Pair L × List (Pair L) × ℕ
  | 0, R, K, k => (R, K, k)
  | fuel + 1, R, K, k =>
    if isOrder3Pair A R then
      (R, K, k)
    else
      strategyWhile S A fuel (xtplePair A R (S k)) (R :: K) (k + 1)

/-- Base case unfolding lemma for `strategyWhile`. -/
theorem strategyWhile_zero (S : ℕ → ℕ) (A : L) (R : Pair L) (K : List (Pair L)) (k : ℕ) :
    strategyWhile S A 0 R K k = (R, K, k) := by
  rfl

/-- Inductive step unfolding lemma for `strategyWhile`. -/
theorem strategyWhile_succ (S : ℕ → ℕ) (A : L) (fuel : ℕ) (R : Pair L)
    (K : List (Pair L)) (k : ℕ) :
    strategyWhile S A (fuel + 1) R K k =
      if isOrder3Pair A R then (R, K, k)
      else strategyWhile S A fuel (xtplePair A R (S k)) (R :: K) (k + 1) := by
  rfl

/-- Mutable state carried between outer loop iterations of `alg:strategy:eval3`. -/
@[ext]
structure StrategyState (L : Type*) where
  /-- Current Montgomery curve coefficient `A`. -/
  A : L
  /-- Current active point `R` on the curve. -/
  R : Pair L
  /-- Stack `K` of intermediate torsion points. -/
  stack : List (Pair L)
  /-- Index `k` into the strategy `S`. -/
  k : ℕ

attribute [nolint defsWithUnderscore]
  StrategyState.A StrategyState.R StrategyState.stack StrategyState.k

/-- One outer-loop iteration `i` of `alg:strategy:eval3` (lines 4–14, `analysis.tex:131-146`),
with optional fault injection at iteration `faultStep` applying `faultOp i` to the computed
codomain coefficient `A_{i+1}` (`analysis.tex:110-117, 401-403`). -/
@[nolint defsWithUnderscore]
def strategyStepWithFault (S : ℕ → ℕ) (fuel : ℕ) (faultStep : Option ℕ)
    (faultOp : ℕ → L → L) (i : ℕ) (st : StrategyState L) : StrategyState L :=
  let res := strategyWhile S st.A fuel st.R st.stack st.k
  let R₁ := res.1
  let K₁ := res.2.1
  let k₁ := res.2.2
  let xK := R₁.x / R₁.z
  let A_raw := xisog3Coeff st.A xK
  let A_next := if faultStep = some i then faultOp i A_raw else A_raw
  let K₂ := K₁.map (xeval3Pair xK)
  ⟨A_next, K₂.headD 0, K₂.tail, k₁⟩

/-- Unfolding lemma for `strategyStepWithFault`. -/
theorem strategyStepWithFault_def (S : ℕ → ℕ) (fuel : ℕ) (faultStep : Option ℕ)
    (faultOp : ℕ → L → L) (i : ℕ) (st : StrategyState L) :
    strategyStepWithFault S fuel faultStep faultOp i st =
      let res := strategyWhile S st.A fuel st.R st.stack st.k
      let R₁ := res.1
      let K₁ := res.2.1
      let k₁ := res.2.2
      let xK := R₁.x / R₁.z
      let A_raw := xisog3Coeff st.A xK
      let A_next := if faultStep = some i then faultOp i A_raw else A_raw
      let K₂ := K₁.map (xeval3Pair xK)
      ⟨A_next, K₂.headD 0, K₂.tail, k₁⟩ := by
  rfl

/-- State of `alg:strategy:eval3` after executing `n` outer iterations `i = 0, ..., n - 1` from
initial curve `A₀` and point `R₀`. -/
@[nolint defsWithUnderscore]
def strategyEval3StateWithFault (S : ℕ → ℕ) (fuel : ℕ) (faultStep : Option ℕ)
    (faultOp : ℕ → L → L) (A₀ : L) (R₀ : Pair L) : ℕ → StrategyState L
  | 0 => ⟨A₀, R₀, [], 0⟩
  | n + 1 =>
    strategyStepWithFault S fuel faultStep faultOp n
      (strategyEval3StateWithFault S fuel faultStep faultOp A₀ R₀ n)

@[simp]
theorem strategyEval3StateWithFault_zero (S : ℕ → ℕ) (fuel : ℕ) (faultStep : Option ℕ)
    (faultOp : ℕ → L → L) (A₀ : L) (R₀ : Pair L) :
    strategyEval3StateWithFault S fuel faultStep faultOp A₀ R₀ 0 = ⟨A₀, R₀, [], 0⟩ := by
  rfl

@[simp]
theorem strategyEval3StateWithFault_succ (S : ℕ → ℕ) (fuel : ℕ) (faultStep : Option ℕ)
    (faultOp : ℕ → L → L) (A₀ : L) (R₀ : Pair L) (n : ℕ) :
    strategyEval3StateWithFault S fuel faultStep faultOp A₀ R₀ (n + 1) =
      strategyStepWithFault S fuel faultStep faultOp n
        (strategyEval3StateWithFault S fuel faultStep faultOp A₀ R₀ n) := by
  rfl

/-- Complete execution of `alg:strategy:eval3` (`analysis.tex:119-152`) for `e₃` steps: runs
`e₃ - 1` outer iterations `i = 0, ..., e₃ - 2` and finishes with the final `xisog3(R)`
(line 148). -/
@[nolint defsWithUnderscore]
def strategyEval3WithFault (S : ℕ → ℕ) (fuel e₃ : ℕ) (faultStep : Option ℕ)
    (faultOp : ℕ → L → L) (A₀ : L) (R₀ : Pair L) : L :=
  let st := strategyEval3StateWithFault S fuel faultStep faultOp A₀ R₀ (e₃ - 1)
  let R_last := (strategyWhile S st.A fuel st.R st.stack st.k).1
  xisog3Coeff st.A (R_last.x / R_last.z)

/-- Unfolding lemma for `strategyEval3WithFault`. -/
theorem strategyEval3WithFault_def (S : ℕ → ℕ) (fuel e₃ : ℕ) (faultStep : Option ℕ)
    (faultOp : ℕ → L → L) (A₀ : L) (R₀ : Pair L) :
    strategyEval3WithFault S fuel e₃ faultStep faultOp A₀ R₀ =
      let st := strategyEval3StateWithFault S fuel faultStep faultOp A₀ R₀ (e₃ - 1)
      let R_last := (strategyWhile S st.A fuel st.R st.stack st.k).1
      xisog3Coeff st.A (R_last.x / R_last.z) := by
  rfl

/-- Unfaulted `alg:strategy:eval3` returning the final curve coefficient `E_{e_3}`. -/
@[nolint defsWithUnderscore]
def strategyEval3 (S : ℕ → ℕ) (fuel e₃ : ℕ) (A₀ : L) (R₀ : Pair L) : L :=
  strategyEval3WithFault S fuel e₃ none (fun _ A ↦ A) A₀ R₀

/-- Unfolding lemma for `strategyEval3`. -/
theorem strategyEval3_def (S : ℕ → ℕ) (fuel e₃ : ℕ) (A₀ : L) (R₀ : Pair L) :
    strategyEval3 S fuel e₃ A₀ R₀ =
      strategyEval3WithFault S fuel e₃ none (fun _ A ↦ A) A₀ R₀ := by
  rfl

/-- Fault-injected `alg:strategy:eval3` injecting a fault at iteration `faultIdx`
(`analysis.tex:110-117, 401-403`). -/
@[nolint defsWithUnderscore]
def faultyStrategyEval3 (S : ℕ → ℕ) (fuel e₃ : ℕ) (A₀ : L) (R₀ : Pair L)
    (faultIdx : ℕ) (faultOp : ℕ → L → L) : L :=
  strategyEval3WithFault S fuel e₃ (some faultIdx) faultOp A₀ R₀

/-- Unfolding lemma for `faultyStrategyEval3`. -/
theorem faultyStrategyEval3_def (S : ℕ → ℕ) (fuel e₃ : ℕ) (A₀ : L) (R₀ : Pair L)
    (faultIdx : ℕ) (faultOp : ℕ → L → L) :
    faultyStrategyEval3 S fuel e₃ A₀ R₀ faultIdx faultOp =
      strategyEval3WithFault S fuel e₃ (some faultIdx) faultOp A₀ R₀ := by
  rfl

/-- The unfaulted `(i+1)`-th codomain Montgomery `A`-coefficient `A_{i+1}` computed at line 139
of `alg:strategy:eval3` in iteration `i`. -/
@[nolint defsWithUnderscore]
def strategyStepCoeff (S : ℕ → ℕ) (fuel : ℕ) (A₀ : L) (R₀ : Pair L) (i : ℕ) : L :=
  let st := strategyEval3StateWithFault S fuel none (fun _ A ↦ A) A₀ R₀ i
  let R₁ := (strategyWhile S st.A fuel st.R st.stack st.k).1
  xisog3Coeff st.A (R₁.x / R₁.z)

/-- Unfolding lemma for `strategyStepCoeff`. -/
theorem strategyStepCoeff_def (S : ℕ → ℕ) (fuel : ℕ) (A₀ : L) (R₀ : Pair L) (i : ℕ) :
    strategyStepCoeff S fuel A₀ R₀ i =
      let st := strategyEval3StateWithFault S fuel none (fun _ A ↦ A) A₀ R₀ i
      let R₁ := (strategyWhile S st.A fuel st.R st.stack st.k).1
      xisog3Coeff st.A (R₁.x / R₁.z) := by
  rfl

/-- Before the fault iteration `faultIdx`, the fault-injected strategy state is identical to the
unfaulted strategy state. -/
theorem strategyEval3StateWithFault_lt_eq (S : ℕ → ℕ) (fuel : ℕ) (faultIdx : ℕ)
    (faultOp : ℕ → L → L) (A₀ : L) (R₀ : Pair L) {n : ℕ} (hn : n ≤ faultIdx) :
    strategyEval3StateWithFault S fuel (some faultIdx) faultOp A₀ R₀ n =
      strategyEval3StateWithFault S fuel none (fun _ A ↦ A) A₀ R₀ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hm : m ≤ faultIdx := Nat.le_of_succ_le hn
    have hne : m ≠ faultIdx := by omega
    rw [strategyEval3StateWithFault_succ, strategyEval3StateWithFault_succ, ih hm]
    simp only [strategyStepWithFault_def]
    have hif : (some faultIdx = some m) = False := by simp [hne.symm]
    simp [hif]

/-- If the fault at iteration `faultIdx` leaves the `(faultIdx + 1)`-th curve coefficient
`strategyStepCoeff` unchanged, then `faultyStrategyEval3` produces the exact same final curve
`E_{e_3}` as unfaulted `strategyEval3`. -/
theorem faultyStrategyEval3_eq_strategyEval3_of_eq (S : ℕ → ℕ) (fuel e₃ : ℕ)
    (A₀ : L) (R₀ : Pair L) (faultIdx : ℕ) (faultOp : ℕ → L → L)
    (heq : faultOp faultIdx (strategyStepCoeff S fuel A₀ R₀ faultIdx) =
      strategyStepCoeff S fuel A₀ R₀ faultIdx) :
    faultyStrategyEval3 S fuel e₃ A₀ R₀ faultIdx faultOp =
      strategyEval3 S fuel e₃ A₀ R₀ := by
  have hstate : ∀ n : ℕ,
      strategyEval3StateWithFault S fuel (some faultIdx) faultOp A₀ R₀ n =
        strategyEval3StateWithFault S fuel none (fun _ A ↦ A) A₀ R₀ n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      by_cases hm : m < faultIdx
      · exact strategyEval3StateWithFault_lt_eq S fuel faultIdx faultOp A₀ R₀ (Nat.succ_le_of_lt hm)
      · by_cases hmeq : m = faultIdx
        · subst hmeq
          have hpre := strategyEval3StateWithFault_lt_eq S fuel m faultOp A₀ R₀ le_rfl
          rw [strategyEval3StateWithFault_succ, strategyEval3StateWithFault_succ, hpre]
          simp only [strategyStepWithFault_def, ↓reduceIte, reduceCtorEq]
          have hstep_eq : faultOp m (strategyStepCoeff S fuel A₀ R₀ m) =
              strategyStepCoeff S fuel A₀ R₀ m := heq
          simpa only [strategyStepCoeff] using congr_arg (fun a ↦
            ({ A := a, R := _, stack := _, k := _ } : StrategyState L)) hstep_eq
        · have hgt : faultIdx < m := by omega
          rw [strategyEval3StateWithFault_succ, strategyEval3StateWithFault_succ, ih]
          simp only [strategyStepWithFault_def]
          have hif : (some faultIdx = some m) = False := by simp [hgt.ne]
          simp [hif]
  rw [faultyStrategyEval3, strategyEval3, strategyEval3WithFault, strategyEval3WithFault,
    hstate (e₃ - 1)]

end StrategyEvaluation

section StrategyLemma1Bridge

variable {K : Type*} [Field K] [DecidableEq K]

/-- **Lemma 1 + `alg:strategy:eval3` fault-invariance theorem (`analysis.tex:110-117`)**:
suppose `(a + ib : c + id)` (`a ≠ c`) is a projective representation of the `(i+1)`-th
Montgomery coefficient `A_{i+1} = strategyStepCoeff S fuel A₀ R₀ i` computed during
`alg:strategy:eval3`. If `A_{i+1} ∈ K` (`isBaseField`), then zeroing the imaginary parts `(a : c)`
preserves `A_{i+1}` by Lemma 1 (`projCoeffToAffine_realPart_eq`), and therefore the entire
faulted strategy evaluation `faultyStrategyEval3` produces the exact same final curve `E_{e_3}` as
unfaulted `strategyEval3`. -/
theorem faultyStrategyEval3_eq_strategyEval3_of_isBaseField
    [Fact (¬ IsSquare (-1 : K))] (h2 : (2 : K) ≠ 0)
    (S : ℕ → ℕ) (fuel e₃ : ℕ) (A₀ : QuadExt K) (R₀ : Pair (QuadExt K)) (i : ℕ)
    (a b c d : K) (hac : a ≠ c)
    (hproj : projCoeffToAffine (⟨a, b⟩ : QuadExt K) ⟨c, d⟩ =
      strategyStepCoeff S fuel A₀ R₀ i)
    (hbase : isBaseField (strategyStepCoeff S fuel A₀ R₀ i)) :
    faultyStrategyEval3 S fuel e₃ A₀ R₀ i
        (fun _ _ ↦ projCoeffToAffine (zeroImag (⟨a, b⟩ : QuadExt K)) (zeroImag ⟨c, d⟩)) =
      strategyEval3 S fuel e₃ A₀ R₀ := by
  refine faultyStrategyEval3_eq_strategyEval3_of_eq S fuel e₃ A₀ R₀ i _ ?_
  rw [← hproj]
  exact projCoeffToAffine_realPart_eq a b c d h2 hac (hproj.symm ▸ hbase)

/-- **Fault perturbation when `A_{i+1} ∉ K`**: if `(a + ib : c + id)` (`a ≠ c`) represents
`A_{i+1} = strategyStepCoeff S fuel A₀ R₀ i` and `¬ isBaseField A_{i+1}`, then zeroing the
imaginary parts strictly changes the `(i+1)`-th Montgomery `A`-coefficient (`A'_{i+1} ≠ A_{i+1}`).
-/
theorem faultyStrategyEval3_step_ne_of_not_isBaseField
    [Fact (¬ IsSquare (-1 : K))] (h2 : (2 : K) ≠ 0)
    (S : ℕ → ℕ) (fuel : ℕ) (A₀ : QuadExt K) (R₀ : Pair (QuadExt K)) (i : ℕ)
    (a b c d : K) (hac : a ≠ c)
    (hproj : projCoeffToAffine (⟨a, b⟩ : QuadExt K) ⟨c, d⟩ =
      strategyStepCoeff S fuel A₀ R₀ i)
    (hnot : ¬ isBaseField (strategyStepCoeff S fuel A₀ R₀ i)) :
    projCoeffToAffine (zeroImag (⟨a, b⟩ : QuadExt K)) (zeroImag ⟨c, d⟩) ≠
      strategyStepCoeff S fuel A₀ R₀ i := by
  rw [← hproj]
  exact projCoeffToAffine_realPart_ne_of_not_isBaseField a b c d h2 hac (hproj.symm ▸ hnot)

end StrategyLemma1Bridge

section ConcreteStrategyWitness

local instance instFactNatPrime71Strategy : Fact (Nat.Prime 71) := ⟨by decide⟩

local instance instFactNotIsSquareNegOneZMod71Strategy : Fact (¬ IsSquare (-1 : ZMod 71)) :=
  ⟨by decide⟩

/-- **Concrete `e₃ = 2` strategy-evaluation witness over `𝔽₇₁²` (`p = 71 = 2³ · 3² - 1`)**:
executes `alg:strategy:eval3` (`strategyEval3`) and fault-injected `faultyStrategyEval3` on
`E : y² = x³ + 6x² + x` over `QuadExt (ZMod 71)` for two order-9 points:
1. `R_in = (4 + 31i : 1)` (`[3]R_in` has `x = 42 ∈ 𝔽₇₁`), where `strategyStepCoeff` gives
   `A₁ = 47 ∈ 𝔽₇₁` (`(49 + 49i : 45 + 45i)`), and zero-imag fault injection leaves both `A₁` and
   the final curve `E₂` (`A₂ = 24`) identical (`faultyStrategyEval3 = strategyEval3`);
2. `R_out = (11 + 30i : 1)` (`[3]R_out` has `x = 41 + 58i ∉ 𝔽₇₁`), where `strategyStepCoeff`
   gives `A₁ = 41 + 25i ∉ 𝔽₇₁` (`(43 + 25i : 39 + 25i)`), and zero-imag fault injection corrupts
   `A₁` to `41` and changes the final curve `E₂` from `43` to `66 + 66i`. -/
theorem sidh_p71_strategy_eval_witness :
    let A6 : QuadExt (ZMod 71) := algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6
    let R_in : Pair (QuadExt (ZMod 71)) := ⟨⟨4, 31⟩, 1⟩
    let R_out : Pair (QuadExt (ZMod 71)) := ⟨⟨11, 30⟩, 1⟩
    let S : ℕ → ℕ := fun _ ↦ 1
    strategyStepCoeff S 2 A6 R_in 0 = algebraMap (ZMod 71) (QuadExt (ZMod 71)) 47 ∧
    isBaseField (strategyStepCoeff S 2 A6 R_in 0) ∧
    projCoeffToAffine (⟨49, 49⟩ : QuadExt (ZMod 71)) ⟨45, 45⟩ =
      strategyStepCoeff S 2 A6 R_in 0 ∧
    faultyStrategyEval3 S 2 2 A6 R_in 0
        (fun _ _ ↦ projCoeffToAffine (zeroImag (⟨49, 49⟩ : QuadExt (ZMod 71)))
          (zeroImag ⟨45, 45⟩)) =
      strategyEval3 S 2 2 A6 R_in ∧
    strategyStepCoeff S 2 A6 R_out 0 = (⟨41, 25⟩ : QuadExt (ZMod 71)) ∧
    ¬ isBaseField (strategyStepCoeff S 2 A6 R_out 0) ∧
    projCoeffToAffine (⟨43, 25⟩ : QuadExt (ZMod 71)) ⟨39, 25⟩ =
      strategyStepCoeff S 2 A6 R_out 0 ∧
    faultyStrategyEval3 S 2 2 A6 R_out 0
        (fun _ _ ↦ projCoeffToAffine (zeroImag (⟨43, 25⟩ : QuadExt (ZMod 71)))
          (zeroImag ⟨39, 25⟩)) ≠
      strategyEval3 S 2 2 A6 R_out := by
  have h2_71 : (2 : ZMod 71) ≠ 0 := by decide
  have hxtpl_in1 : xtplPair (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6) ⟨⟨4, 31⟩, 1⟩ =
      ⟨⟨54, 44⟩, ⟨52, 45⟩⟩ :=
    Pair.ext (by rw [xtplPair_x]; ext <;> decide) (by rw [xtplPair_z]; ext <;> decide)
  have hxtpl_in2z : (xtplPair (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6)
      ⟨⟨54, 44⟩, ⟨52, 45⟩⟩).z = 0 := by
    rw [xtplPair_z]; ext <;> decide
  have hord_in0 : isOrder3Pair (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6) ⟨⟨4, 31⟩, 1⟩ =
      false := by
    rw [isOrder3Pair_def, hxtpl_in1]; decide
  have hord_in1 : isOrder3Pair (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6)
      ⟨⟨54, 44⟩, ⟨52, 45⟩⟩ = true := by
    rw [isOrder3Pair_def, hxtpl_in2z]; decide
  have hwhile_in : strategyWhile (fun _ ↦ 1) (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6) 2
      ⟨⟨4, 31⟩, 1⟩ [] 0 = (⟨⟨54, 44⟩, ⟨52, 45⟩⟩, [⟨⟨4, 31⟩, 1⟩], 1) := by
    rw [strategyWhile_succ]
    simp only [hord_in0, Bool.false_eq_true, ↓reduceIte]
    rw [xtplePair_succ, xtplePair_zero, hxtpl_in1, strategyWhile_succ]
    simp only [hord_in1, ↓reduceIte]
  have hdiv_in : (⟨54, 44⟩ : QuadExt (ZMod 71)) / ⟨52, 45⟩ = ⟨42, 0⟩ := by
    rw [div_eq_iff (by decide)]; ext <;> decide
  have hstep_in : strategyStepCoeff (fun _ ↦ 1) 2
      (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6) ⟨⟨4, 31⟩, 1⟩ 0 =
      algebraMap (ZMod 71) (QuadExt (ZMod 71)) 47 := by
    rw [strategyStepCoeff_def, strategyEval3StateWithFault_zero]
    dsimp only
    rw [hwhile_in]
    dsimp only
    rw [hdiv_in, xisog3Coeff_def]
    ext <;> decide
  have hproj_in : projCoeffToAffine (⟨49, 49⟩ : QuadExt (ZMod 71)) ⟨45, 45⟩ =
      strategyStepCoeff (fun _ ↦ 1) 2 (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6)
        ⟨⟨4, 31⟩, 1⟩ 0 := by
    rw [hstep_in, projCoeffToAffine_def, div_eq_iff (sub_ne_zero.mpr (by decide))]
    ext <;> decide
  have hbase_in : isBaseField (strategyStepCoeff (fun _ ↦ 1) 2
      (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6) ⟨⟨4, 31⟩, 1⟩ 0) := by
    rw [hstep_in]
    exact isBaseField_algebraMap 47
  have hfault_in := faultyStrategyEval3_eq_strategyEval3_of_isBaseField h2_71 (fun _ ↦ 1) 2 2
    (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6) ⟨⟨4, 31⟩, 1⟩ 0 49 49 45 45
    (by decide) hproj_in hbase_in
  have hxtpl_out1 : xtplPair (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6) ⟨⟨11, 30⟩, 1⟩ =
      ⟨⟨2, 60⟩, ⟨3, 18⟩⟩ :=
    Pair.ext (by rw [xtplPair_x]; ext <;> decide) (by rw [xtplPair_z]; ext <;> decide)
  have hxtpl_out2z : (xtplPair (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6)
      ⟨⟨2, 60⟩, ⟨3, 18⟩⟩).z = 0 := by
    rw [xtplPair_z]; ext <;> decide
  have hord_out0 : isOrder3Pair (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6) ⟨⟨11, 30⟩, 1⟩ =
      false := by
    rw [isOrder3Pair_def, hxtpl_out1]; decide
  have hord_out1 : isOrder3Pair (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6)
      ⟨⟨2, 60⟩, ⟨3, 18⟩⟩ = true := by
    rw [isOrder3Pair_def, hxtpl_out2z]; decide
  have hwhile_out0 : strategyWhile (fun _ ↦ 1) (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6) 2
      ⟨⟨11, 30⟩, 1⟩ [] 0 = (⟨⟨2, 60⟩, ⟨3, 18⟩⟩, [⟨⟨11, 30⟩, 1⟩], 1) := by
    rw [strategyWhile_succ]
    simp only [hord_out0, Bool.false_eq_true, ↓reduceIte]
    rw [xtplePair_succ, xtplePair_zero, hxtpl_out1, strategyWhile_succ]
    simp only [hord_out1, ↓reduceIte]
  have hdiv_out0 : (⟨2, 60⟩ : QuadExt (ZMod 71)) / ⟨3, 18⟩ = ⟨41, 58⟩ := by
    rw [div_eq_iff (by decide)]; ext <;> decide
  have hA1_out : xisog3Coeff (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6) ⟨41, 58⟩ =
      (⟨41, 25⟩ : QuadExt (ZMod 71)) := by
    rw [xisog3Coeff_def]; ext <;> decide
  have hstep_out : strategyStepCoeff (fun _ ↦ 1) 2
      (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6) ⟨⟨11, 30⟩, 1⟩ 0 =
      (⟨41, 25⟩ : QuadExt (ZMod 71)) := by
    rw [strategyStepCoeff_def, strategyEval3StateWithFault_zero]
    dsimp only
    rw [hwhile_out0]
    dsimp only
    rw [hdiv_out0, hA1_out]
  have hnot_out : ¬ isBaseField (strategyStepCoeff (fun _ ↦ 1) 2
      (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6) ⟨⟨11, 30⟩, 1⟩ 0) := by
    rw [hstep_out, isBaseField_def]
    decide
  have hproj_out : projCoeffToAffine (⟨43, 25⟩ : QuadExt (ZMod 71)) ⟨39, 25⟩ =
      strategyStepCoeff (fun _ ↦ 1) 2 (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6)
        ⟨⟨11, 30⟩, 1⟩ 0 := by
    rw [hstep_out, projCoeffToAffine_def, div_eq_iff (sub_ne_zero.mpr (by decide))]
    ext <;> decide
  have heval_out : xeval3Pair (⟨41, 58⟩ : QuadExt (ZMod 71)) ⟨⟨11, 30⟩, 1⟩ =
      ⟨⟨30, 38⟩, ⟨45, 47⟩⟩ := by
    rw [xeval3Pair_def]
    refine Pair.ext ?_ ?_ <;> ext <;> decide
  have hxtpl_out_ev_z : (xtplPair (⟨41, 25⟩ : QuadExt (ZMod 71))
      ⟨⟨30, 38⟩, ⟨45, 47⟩⟩).z = 0 := by
    rw [xtplPair_z]; ext <;> decide
  have hord_out_ev : isOrder3Pair (⟨41, 25⟩ : QuadExt (ZMod 71)) ⟨⟨30, 38⟩, ⟨45, 47⟩⟩ =
      true := by
    rw [isOrder3Pair_def, hxtpl_out_ev_z]; decide
  have hdiv_out1 : (⟨30, 38⟩ : QuadExt (ZMod 71)) / ⟨45, 47⟩ = ⟨5, 54⟩ := by
    rw [div_eq_iff (by decide)]; ext <;> decide
  have hclean_out : strategyEval3 (fun _ ↦ 1) 2 2
      (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6) ⟨⟨11, 30⟩, 1⟩ =
      (⟨43, 0⟩ : QuadExt (ZMod 71)) := by
    rw [strategyEval3_def, strategyEval3WithFault_def,
      show (2 - 1 : ℕ) = 1 from rfl, strategyEval3StateWithFault_succ,
      strategyEval3StateWithFault_zero, strategyStepWithFault_def]
    dsimp only
    rw [hwhile_out0]
    dsimp only
    rw [hdiv_out0, hA1_out]
    simp only [reduceCtorEq, ↓reduceIte, List.map_cons, List.map_nil, heval_out,
      List.headD_cons, List.tail_cons]
    rw [strategyWhile_succ]
    simp only [hord_out_ev, ↓reduceIte]
    rw [hdiv_out1, xisog3Coeff_def]
    ext <;> decide
  have hAf : projCoeffToAffine (zeroImag (⟨43, 25⟩ : QuadExt (ZMod 71))) (zeroImag ⟨39, 25⟩) =
      ⟨41, 0⟩ := by
    rw [zeroImag_def, zeroImag_def, projCoeffToAffine_def,
      div_eq_iff (sub_ne_zero.mpr (by decide))]
    ext <;> decide
  have hxtpl_f1 : xtplPair (⟨41, 0⟩ : QuadExt (ZMod 71)) ⟨⟨30, 38⟩, ⟨45, 47⟩⟩ =
      ⟨⟨58, 51⟩, ⟨54, 54⟩⟩ :=
    Pair.ext (by rw [xtplPair_x]; ext <;> decide) (by rw [xtplPair_z]; ext <;> decide)
  have hxtpl_f2 : xtplPair (⟨41, 0⟩ : QuadExt (ZMod 71)) ⟨⟨58, 51⟩, ⟨54, 54⟩⟩ =
      ⟨⟨14, 13⟩, ⟨6, 56⟩⟩ :=
    Pair.ext (by rw [xtplPair_x]; ext <;> decide) (by rw [xtplPair_z]; ext <;> decide)
  have hord_f1 : isOrder3Pair (⟨41, 0⟩ : QuadExt (ZMod 71)) ⟨⟨30, 38⟩, ⟨45, 47⟩⟩ = false := by
    rw [isOrder3Pair_def, hxtpl_f1]; decide
  have hord_f2 : isOrder3Pair (⟨41, 0⟩ : QuadExt (ZMod 71)) ⟨⟨58, 51⟩, ⟨54, 54⟩⟩ = false := by
    rw [isOrder3Pair_def, hxtpl_f2]; decide
  have hdiv_f : (⟨14, 13⟩ : QuadExt (ZMod 71)) / ⟨6, 56⟩ = ⟨11, 6⟩ := by
    rw [div_eq_iff (by decide)]; ext <;> decide
  have hfault_val : faultyStrategyEval3 (fun _ ↦ 1) 2 2
      (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6) ⟨⟨11, 30⟩, 1⟩ 0
      (fun _ _ ↦ projCoeffToAffine (zeroImag (⟨43, 25⟩ : QuadExt (ZMod 71)))
        (zeroImag ⟨39, 25⟩)) =
      (⟨66, 66⟩ : QuadExt (ZMod 71)) := by
    rw [faultyStrategyEval3_def, strategyEval3WithFault_def,
      show (2 - 1 : ℕ) = 1 from rfl, strategyEval3StateWithFault_succ,
      strategyEval3StateWithFault_zero, strategyStepWithFault_def]
    dsimp only
    rw [hwhile_out0]
    dsimp only
    rw [hdiv_out0]
    simp only [↓reduceIte, hAf, List.map_cons, List.map_nil, heval_out,
      List.headD_cons, List.tail_cons]
    rw [strategyWhile_succ]
    simp only [hord_f1, Bool.false_eq_true, ↓reduceIte]
    rw [xtplePair_succ, xtplePair_zero, hxtpl_f1, strategyWhile_succ]
    simp only [hord_f2, Bool.false_eq_true, ↓reduceIte]
    rw [xtplePair_succ, xtplePair_zero, hxtpl_f2, strategyWhile_zero]
    dsimp only
    rw [hdiv_f, xisog3Coeff_def]
    ext <;> decide
  have hfault_out : faultyStrategyEval3 (fun _ ↦ 1) 2 2
        (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6) ⟨⟨11, 30⟩, 1⟩ 0
        (fun _ _ ↦ projCoeffToAffine (zeroImag (⟨43, 25⟩ : QuadExt (ZMod 71)))
          (zeroImag ⟨39, 25⟩)) ≠
      strategyEval3 (fun _ ↦ 1) 2 2 (algebraMap (ZMod 71) (QuadExt (ZMod 71)) 6)
        ⟨⟨11, 30⟩, 1⟩ := by
    rw [hfault_val, hclean_out]
    decide
  exact ⟨hstep_in, hbase_in, hproj_in, hfault_in, hstep_out, hnot_out, hproj_out, hfault_out⟩

end ConcreteStrategyWitness

end Papers.arxiv_2202_04896
