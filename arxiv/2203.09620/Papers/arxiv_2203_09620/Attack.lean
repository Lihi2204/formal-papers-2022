module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Adamoudis, K. A. Draziotis, "Message
   recovery attack to NTRU using a lattice independent from the public key", arXiv:2203.09620,
   https://arxiv.org/abs/2203.09620. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2203_09620.NTRULattice

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Results, Proposition 3.1, and the NTRU Message Recovery Attack

This module formalizes Sections 3 and 4 of Marios Adamoudis and K. A. Draziotis,
*Message recovery attack to NTRU using a lattice independent from the public key*
(`arXiv:2203.09620`, `main.tex:242-425`).

## Main definitions

* `LambdaOneAssumption`: Assumption (\ref{assumption}) `λ₁(ℒ_a) > q^{1/y}` (`main.tex:260-263`).
* `HeuristicInequality`: the heuristic inequality (\ref{heuristic_inequality})
  `0.35 √q > q^{1/y}` (`main.tex:269-271`).
* `ntruBabaiOutput`, `ntruBabaiAttack`: Algorithm 1 (`main.tex:364-375`) instantiated with
  `Cslib.Algorithms.LatticeReduction.babai`.

## Main results

* `gaussianHeuristic_ntruLattice_eq`: exact identity
  `√(2N / (2πe)) · det(M_a)^{1/(2N)} = √(qN / (πe))` (`main.tex:266`).
* `prop1`, `prop1_exists_unique`: Proposition 3.1 (, `main.tex:275-326`).
* `remark_cvp_generalized`, `classic_cvp_recovery`: Remark 3.1 (,
  `main.tex:327-329`), showing Proposition 3.1 generalizes the classic CVP attack.
* `attack_reduction_eq`, `ntru_message_recovery`: Section 4 attack reduction and message recovery
  (`main.tex:334-358`).
* `ntruBabaiOutput_cvp_approx`, `ntruBabaiAttack_recovers_message`: approximation and recovery
  guarantees for Algorithm 1 using `Cslib.Algorithms.LatticeReduction.babai`.
* `remark4_1_examples_not_heuristicInequality`: verification of Remark 4.1 (`main.tex:414-416`)
  that Examples 1–7 do not satisfy the heuristic inequality (\ref{heuristic_inequality}).
* `remark_dist_sq_bound`, `remark_y_bound_iff`, `remark_message_recovery_of_y_lt`: Remark 4.3
  (`main.tex:420-425`).
-/

public section

namespace Papers.arxiv_2203_09620

open scoped BigOperators
open Cslib.Algorithms.LatticeReduction ZLattice

section AuxiliaryResults

/-- Standing Assumption (\ref{assumption}) (`main.tex:260-263`):
`λ₁(ℒ_a) > q^{1/y}`. -/
def LambdaOneAssumption {N : ℕ} (q : ℕ) (y : ℝ) (a : Fin N → ℤ) : Prop :=
  (q : ℝ) ^ (1 / y) < ZLattice.minimum (ntruLattice q a)

/-- Characterization of `LambdaOneAssumption`. -/
theorem lambdaOneAssumption_iff {N : ℕ} {q : ℕ} {y : ℝ} {a : Fin N → ℤ} :
    LambdaOneAssumption q y a ↔ (q : ℝ) ^ (1 / y) < ZLattice.minimum (ntruLattice q a) := by
  rfl

/-- Heuristic inequality (\ref{heuristic_inequality}) (`main.tex:269-271`):
`0.35 * √q > q^{1/y}`. -/
def HeuristicInequality (q : ℕ) (y : ℝ) : Prop :=
  (q : ℝ) ^ (1 / y) < (0.35 : ℝ) * Real.sqrt (q : ℝ)

/-- Characterization of `HeuristicInequality`. -/
theorem heuristicInequality_iff {q : ℕ} {y : ℝ} :
    HeuristicInequality q y ↔ (q : ℝ) ^ (1 / y) < (0.35 : ℝ) * Real.sqrt (q : ℝ) := by
  rfl

/-- Exact Gaussian heuristic identity for `ℒ_a` (`main.tex:265-266`):
`√(2N / (2πe)) · vol(ℒ_a)^{1/(2N)} = √(qN / (πe))`. -/
theorem gaussianHeuristic_ntruLattice_eq {N q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (a : Fin N → ℤ) :
    let _ : DiscreteTopology (ntruLattice q a) := discreteTopology_ntruLattice hq a
    let _ : IsZLattice ℝ (ntruLattice q a) := isZLattice_ntruLattice hq a
    Real.sqrt ((2 * (N : ℝ)) / (2 * Real.pi * Real.exp 1)) *
        (ZLattice.covolume (ntruLattice q a)) ^ (1 / (2 * (N : ℝ))) =
      Real.sqrt (((q : ℝ) * (N : ℝ)) / (Real.pi * Real.exp 1)) := by
  let _ : DiscreteTopology (ntruLattice q a) := discreteTopology_ntruLattice hq a
  let _ : IsZLattice ℝ (ntruLattice q a) := isZLattice_ntruLattice hq a
  rw [covolume_ntruLattice hq a]
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcov : ((q : ℝ) ^ N) ^ (1 / (2 * (N : ℝ))) = Real.sqrt (q : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0, Real.sqrt_eq_rpow]
    congr 1
    field_simp [hN0]
  rw [hcov, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

/-- Proposition 3.1 (, `main.tex:275-326`):
Suppose `a(x) ⋆ m(x) = b(x) + c(x)` in `R_q`, `λ₁(ℒ_a) > q^{1/y}` (Assumption (\ref{assumption})),
and `E ∈ ℤ^{2N}` satisfies `‖(m, c) - E‖ < (1/2) q^{1/y}`. Then any exact CVP oracle output `w`
on `(ℒ_a, E + (0_N, b))` equals `u = (m, b + c)`, and hence `w - (0_N, b) = (m, c)`. -/
theorem prop1 {N : ℕ} (hN : 0 < N) {q : ℕ} {y : ℝ} {a m c b : Fin N → ℤ}
    {E : Fin (N + N) → ℤ}
    (hAssump : LambdaOneAssumption q y a)
    (hEq : reduceMod q N (polyOfVec a) * reduceMod q N (polyOfVec m) =
      reduceMod q N (polyOfVec b) + reduceMod q N (polyOfVec c))
    (hClose : ‖intToEuclidean (Fin.append m c) - intToEuclidean E‖ <
      (1 / 2 : ℝ) * (q : ℝ) ^ (1 / y))
    {w : EuclideanSpace ℝ (Fin (N + N))}
    (hw : CVP.IsSolution 1 (ntruLattice q a)
      (intToEuclidean (E + Fin.append (0 : Fin N → ℤ) b)) w) :
    w = intToEuclidean (Fin.append m (b + c)) ∧
      w - intToEuclidean (Fin.append (0 : Fin N → ℤ) b) = intToEuclidean (Fin.append m c) := by
  let u : EuclideanSpace ℝ (Fin (N + N)) := intToEuclidean (Fin.append m (b + c))
  let bTarget : EuclideanSpace ℝ (Fin (N + N)) :=
    intToEuclidean (E + Fin.append (0 : Fin N → ℤ) b)
  have hu : u ∈ ntruLattice q a := by
    rw [intToEuclidean_mem_ntruLattice_iff, append_mem_ntruIntLattice_iff hN, mul_comm, hEq,
      polyOfVec_add, map_add]
  have hsub : u - intToEuclidean (Fin.append (0 : Fin N → ℤ) b) =
      intToEuclidean (Fin.append m c) := by
    change intToEuclidean (Fin.append m (b + c)) - intToEuclidean (Fin.append 0 b) =
      intToEuclidean (Fin.append m c)
    rw [← map_sub, ← append_sub, sub_zero, add_sub_cancel_left]
  have hdiff : u - bTarget = intToEuclidean (Fin.append m c) - intToEuclidean E := by
    change intToEuclidean (Fin.append m (b + c)) - intToEuclidean (E + Fin.append 0 b) =
      intToEuclidean (Fin.append m c) - intToEuclidean E
    rw [map_add, ← sub_sub, sub_right_comm, hsub]
  have hw_dist : ‖w - bTarget‖ < (1 / 2 : ℝ) * (q : ℝ) ^ (1 / y) := by
    calc
      ‖w - bTarget‖ ≤ 1 * ‖u - bTarget‖ := hw.dist_le u hu
      _ = ‖intToEuclidean (Fin.append m c) - intToEuclidean E‖ := by rw [one_mul, hdiff]
      _ < (1 / 2 : ℝ) * (q : ℝ) ^ (1 / y) := hClose
  have hwu_lt : ‖w - u‖ < (q : ℝ) ^ (1 / y) := by
    calc
      ‖w - u‖ ≤ ‖w - bTarget‖ + ‖bTarget - u‖ := norm_sub_le_norm_sub_add_norm_sub w bTarget u
      _ = ‖w - bTarget‖ + ‖u - bTarget‖ := by rw [norm_sub_rev bTarget u]
      _ < (1 / 2 : ℝ) * (q : ℝ) ^ (1 / y) + (1 / 2 : ℝ) * (q : ℝ) ^ (1 / y) := by
          rw [hdiff]; linarith
      _ = (q : ℝ) ^ (1 / y) := by ring
  have hwu : w = u := by
    by_contra hne
    have hmin : ZLattice.minimum (ntruLattice q a) ≤ ‖w - u‖ :=
      ZLattice.minimum_le_norm_sub hw.mem hu hne
    unfold LambdaOneAssumption at hAssump
    linarith
  exact ⟨hwu, hwu ▸ hsub⟩

/-- Existence and uniqueness companion to Proposition 3.1 (, `main.tex:275-326`):
for `q > 0`, `u = (m, b + c)` is the unique exact CVP solution on `(ℒ_a, E + (0_N, b))`. -/
theorem prop1_exists_unique {N : ℕ} (hN : 0 < N) {q : ℕ} (hq : 0 < q) {y : ℝ}
    {a m c b : Fin N → ℤ} {E : Fin (N + N) → ℤ}
    (hAssump : LambdaOneAssumption q y a)
    (hEq : reduceMod q N (polyOfVec a) * reduceMod q N (polyOfVec m) =
      reduceMod q N (polyOfVec b) + reduceMod q N (polyOfVec c))
    (hClose : ‖intToEuclidean (Fin.append m c) - intToEuclidean E‖ <
      (1 / 2 : ℝ) * (q : ℝ) ^ (1 / y)) :
    ∃! w : EuclideanSpace ℝ (Fin (N + N)),
      CVP.IsSolution 1 (ntruLattice q a)
        (intToEuclidean (E + Fin.append (0 : Fin N → ℤ) b)) w ∧
      w = intToEuclidean (Fin.append m (b + c)) := by
  have : DiscreteTopology (ntruLattice q a) := discreteTopology_ntruLattice hq a
  obtain ⟨w₀, hw₀⟩ := CVP.exists_isSolution_one (ntruLattice q a)
    (intToEuclidean (E + Fin.append (0 : Fin N → ℤ) b))
  have hwu := (prop1 hN hAssump hEq hClose hw₀).1
  refine ⟨intToEuclidean (Fin.append m (b + c)), ⟨hwu ▸ hw₀, rfl⟩, ?_⟩
  rintro w ⟨_, rfl⟩
  rfl

/-- Remark 3.1 (, `main.tex:327-329`):
Applying Proposition 3.1 to the public-key lattice `L_h` with target `(0_N, e) + E` generalizes
the classic CVP attack and recovers `m` from `w` via `e - w[N : 2N]`. -/
theorem remark_cvp_generalized {N : ℕ} (hN : 0 < N) {p q : ℕ} {y : ℝ}
    {h r m e : Fin N → ℤ} {E : Fin (N + N) → ℤ}
    (hAssump : LambdaOneAssumption q y h)
    (he : IsNTRUEncryption p q h r m e)
    (hClose : ‖intToEuclidean (Fin.append ((p : ℤ) • r) (-m)) - intToEuclidean E‖ <
      (1 / 2 : ℝ) * (q : ℝ) ^ (1 / y))
    {w : EuclideanSpace ℝ (Fin (N + N))}
    (hw : CVP.IsSolution 1 (ntruLattice q h)
      (intToEuclidean (E + Fin.append (0 : Fin N → ℤ) e)) w) :
    w = intToEuclidean (Fin.append ((p : ℤ) • r) (e - m)) ∧
      ∀ i : Fin N, (e i : ℝ) - w (Fin.natAdd N i) = (m i : ℝ) := by
  have hEq : reduceMod q N (polyOfVec h) * reduceMod q N (polyOfVec ((p : ℤ) • r)) =
      reduceMod q N (polyOfVec e) + reduceMod q N (polyOfVec (-m)) := by
    rw [he.reduceMod_eq, reduceMod_polyOfVec_natSmul, polyOfVec_neg, map_neg]
    ring
  have hres := (prop1 hN hAssump hEq hClose hw).1
  have hsub : e + -m = e - m := sub_eq_add_neg e m |>.symm
  rw [hsub] at hres
  refine ⟨hres, fun i ↦ ?_⟩
  rw [hres, intToEuclidean_apply, Fin.append_right, Pi.sub_apply, Int.cast_sub]
  ring

/-- Special case `E = 0` of Remark 3.1: the classic CVP message recovery attack on `L_h`
(`main.tex:200-209, 327-329`). -/
theorem classic_cvp_recovery {N : ℕ} (hN : 0 < N) {p q : ℕ} {y : ℝ}
    {h r m e : Fin N → ℤ}
    (hAssump : LambdaOneAssumption q y h)
    (he : IsNTRUEncryption p q h r m e)
    (hClose : ‖intToEuclidean (Fin.append ((p : ℤ) • r) (-m))‖ <
      (1 / 2 : ℝ) * (q : ℝ) ^ (1 / y))
    {w : EuclideanSpace ℝ (Fin (N + N))}
    (hw : CVP.IsSolution 1 (ntruLattice q h)
      (intToEuclidean (Fin.append (0 : Fin N → ℤ) e)) w) :
    w = intToEuclidean (Fin.append ((p : ℤ) • r) (e - m)) ∧
      ∀ i : Fin N, (e i : ℝ) - w (Fin.natAdd N i) = (m i : ℝ) := by
  refine remark_cvp_generalized (E := 0) hN hAssump he ?_ ?_
  · simpa only [map_zero, sub_zero] using hClose
  · simpa only [zero_add] using hw

end AuxiliaryResults

section TheAttack

/-- Algebraic reduction in Section 4 (, `main.tex:334-345`):
multiplying `e ≡ p r ⋆ h + m (mod q)` by `a` yields `a ⋆ m ≡ b + c (mod q)` in `R_q`
where `b ≡ a ⋆ e (mod q)` and `c ≡ -p a ⋆ r ⋆ h (mod q)`. -/
theorem attack_reduction_eq {N p q : ℕ} {a h r m e b c : Fin N → ℤ}
    (he : IsNTRUEncryption p q h r m e)
    (hb : reduceMod q N (polyOfVec b) =
      reduceMod q N (polyOfVec a) * reduceMod q N (polyOfVec e))
    (hc : reduceMod q N (polyOfVec c) =
      -((p : ConvRingMod q N) * reduceMod q N (polyOfVec a) *
        reduceMod q N (polyOfVec r) * reduceMod q N (polyOfVec h))) :
    reduceMod q N (polyOfVec a) * reduceMod q N (polyOfVec m) =
      reduceMod q N (polyOfVec b) + reduceMod q N (polyOfVec c) := by
  rw [hb, hc, he.reduceMod_eq]
  ring

/-- Main Message Recovery Attack Theorem (`main.tex:334-358`):
Given ciphertext `e ≡ p r ⋆ h + m (mod q)`, any public-key-independent polynomial `a`,
`b ≡ a ⋆ e (mod q)`, `c ≡ -p a ⋆ r ⋆ h (mod q)`, Assumption (\ref{assumption})
`λ₁(ℒ_a) > q^{1/y}`, and `E ∈ ℤ^{2N}` with `‖(m, c) - E‖ < (1/2) q^{1/y}`, any exact CVP
oracle output `w` on `(ℒ_a, E + (0_N, b))` equals `(m, b + c)` and recovers the plaintext
coefficients `w_0 = m_0, …, w_{N-1} = m_{N-1}`. -/
theorem ntru_message_recovery {N : ℕ} (hN : 0 < N) {p q : ℕ} {y : ℝ}
    {a h r m e b c : Fin N → ℤ} {E : Fin (N + N) → ℤ}
    (hAssump : LambdaOneAssumption q y a)
    (he : IsNTRUEncryption p q h r m e)
    (hb : reduceMod q N (polyOfVec b) =
      reduceMod q N (polyOfVec a) * reduceMod q N (polyOfVec e))
    (hc : reduceMod q N (polyOfVec c) =
      -((p : ConvRingMod q N) * reduceMod q N (polyOfVec a) *
        reduceMod q N (polyOfVec r) * reduceMod q N (polyOfVec h)))
    (hClose : ‖intToEuclidean (Fin.append m c) - intToEuclidean E‖ <
      (1 / 2 : ℝ) * (q : ℝ) ^ (1 / y))
    {w : EuclideanSpace ℝ (Fin (N + N))}
    (hw : CVP.IsSolution 1 (ntruLattice q a)
      (intToEuclidean (E + Fin.append (0 : Fin N → ℤ) b)) w) :
    w = intToEuclidean (Fin.append m (b + c)) ∧
      ∀ i : Fin N, w (Fin.castAdd N i) = (m i : ℝ) := by
  have hEq := attack_reduction_eq he hb hc
  have hwu := (prop1 hN hAssump hEq hClose hw).1
  refine ⟨hwu, fun i ↦ ?_⟩
  rw [hwu, intToEuclidean_apply, Fin.append_left]

/-- Intermediate lattice vector computed by Step 5 of Algorithm 1 (`main.tex:373`) via
`Cslib.Algorithms.LatticeReduction.babai`. -/
def ntruBabaiOutput {N : ℕ} (q : ℕ) (a b : Fin N → ℤ) (E : Fin (N + N) → ℤ) :
    Fin (N + N) → ℤ :=
  (babai (ntruBasisVector q a) (Vector.ofFn (E + Fin.append (0 : Fin N → ℤ) b))).get

/-- Algorithm 1 (`main.tex:364-375`): given `a`, ciphertext `e`, and approximation `E`,
computes `b ← a ⋆ e mod q`, calls `babai` on `(ℒ_a, (0_N; b) + E)`, and returns the first `N`
coordinates `w[0 : N - 1]`. -/
def ntruBabaiAttack {N : ℕ} (q : ℕ) (a e : Fin N → ℤ) (E : Fin (N + N) → ℤ) : Fin N → ℤ :=
  fun i ↦ ntruBabaiOutput q a (fun k ↦ starMul a e k % (q : ℤ)) E (Fin.castAdd N i)

/-- Step 5 of Algorithm 1 solves `CVP_{2^N}` on `ℒ_a` (`main.tex:176-179, 373`). -/
theorem ntruBabaiOutput_cvp_approx {N : ℕ} {q : ℕ} (hq : 0 < q) (a b : Fin N → ℤ)
    (E : Fin (N + N) → ℤ) :
    CVP.IsSolution ((2 : ℝ) ^ (N : ℝ)) (ntruLattice q a)
      (intToEuclidean (E + Fin.append (0 : Fin N → ℤ) b))
      (intToEuclidean (ntruBabaiOutput q a b E)) := by
  have h := CVP.babai_isSolution (ntruBasisVector q a)
    (linearIndependent_realRows_ntruBasisVector hq a)
    (Vector.ofFn (E + Fin.append (0 : Fin N → ℤ) b))
  rw [span_realRows_ntruBasisVector] at h
  have hget : (Vector.ofFn (E + Fin.append (0 : Fin N → ℤ) b)).get =
      E + Fin.append (0 : Fin N → ℤ) b := by
    funext k
    change (Vector.ofFn (E + Fin.append (0 : Fin N → ℤ) b))[(k : ℕ)] = _
    simp only [Vector.getElem_ofFn]
  have hpow : ((N + N : ℕ) : ℝ) / 2 = (N : ℝ) := by
    push_cast
    ring
  rw [hget, hpow] at h
  exact h

/-- Deterministic message recovery guarantee for Algorithm 1 (`main.tex:364-375`):
if `λ₁(ℒ_a) > q^{1/y}` and `((2 : ℝ)^N + 1) * ‖(m, c) - E‖ < q^{1/y}`, then
`ntruBabaiAttack q a e E` recovers `m` exactly. -/
theorem ntruBabaiAttack_recovers_message {N : ℕ} (hN : 0 < N) {p q : ℕ} (hq : 0 < q) {y : ℝ}
    {a h r m e c : Fin N → ℤ} {E : Fin (N + N) → ℤ}
    (hAssump : LambdaOneAssumption q y a)
    (he : IsNTRUEncryption p q h r m e)
    (hc : reduceMod q N (polyOfVec c) =
      -((p : ConvRingMod q N) * reduceMod q N (polyOfVec a) *
        reduceMod q N (polyOfVec r) * reduceMod q N (polyOfVec h)))
    (hClose : ((2 : ℝ) ^ (N : ℝ) + 1) *
      ‖intToEuclidean (Fin.append m c) - intToEuclidean E‖ < (q : ℝ) ^ (1 / y)) :
    ntruBabaiAttack q a e E = m := by
  let b : Fin N → ℤ := fun k ↦ starMul a e k % (q : ℤ)
  have hb : reduceMod q N (polyOfVec b) =
      reduceMod q N (polyOfVec a) * reduceMod q N (polyOfVec e) := by
    rw [← map_mul, ← polyOfVec_starMul, reduceMod_polyOfVec_eq_iff hN]
    intro k
    have hdvd : (q : ℤ) ∣ starMul a e k % (q : ℤ) - starMul a e k := by
      refine ⟨-(starMul a e k / (q : ℤ)), ?_⟩
      linarith [Int.mul_ediv_add_emod (starMul a e k) (q : ℤ)]
    exact sub_eq_zero.mp (by
      rw [← Int.cast_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd)
  have hEq := attack_reduction_eq he hb hc
  let u : EuclideanSpace ℝ (Fin (N + N)) := intToEuclidean (Fin.append m (b + c))
  let bTarget : EuclideanSpace ℝ (Fin (N + N)) :=
    intToEuclidean (E + Fin.append (0 : Fin N → ℤ) b)
  let w : EuclideanSpace ℝ (Fin (N + N)) := intToEuclidean (ntruBabaiOutput q a b E)
  have hu : u ∈ ntruLattice q a := by
    rw [intToEuclidean_mem_ntruLattice_iff, append_mem_ntruIntLattice_iff hN, mul_comm, hEq,
      polyOfVec_add, map_add]
  have hsub : u - intToEuclidean (Fin.append (0 : Fin N → ℤ) b) =
      intToEuclidean (Fin.append m c) := by
    change intToEuclidean (Fin.append m (b + c)) - intToEuclidean (Fin.append 0 b) =
      intToEuclidean (Fin.append m c)
    rw [← map_sub, ← append_sub, sub_zero, add_sub_cancel_left]
  have hdiff : u - bTarget = intToEuclidean (Fin.append m c) - intToEuclidean E := by
    change intToEuclidean (Fin.append m (b + c)) - intToEuclidean (E + Fin.append 0 b) =
      intToEuclidean (Fin.append m c) - intToEuclidean E
    rw [map_add, ← sub_sub, sub_right_comm, hsub]
  have happrox := ntruBabaiOutput_cvp_approx hq a b E
  have hwu_lt : ‖w - u‖ < (q : ℝ) ^ (1 / y) := by
    calc
      ‖w - u‖ ≤ ‖w - bTarget‖ + ‖bTarget - u‖ := norm_sub_le_norm_sub_add_norm_sub w bTarget u
      _ = ‖w - bTarget‖ + ‖u - bTarget‖ := by rw [norm_sub_rev bTarget u]
      _ ≤ (2 : ℝ) ^ (N : ℝ) * ‖u - bTarget‖ + ‖u - bTarget‖ := by
          linarith [happrox.dist_le u hu]
      _ = ((2 : ℝ) ^ (N : ℝ) + 1) * ‖intToEuclidean (Fin.append m c) - intToEuclidean E‖ := by
          rw [hdiff]; ring
      _ < (q : ℝ) ^ (1 / y) := hClose
  have hwu : w = u := by
    by_contra hne
    have hmin := ZLattice.minimum_le_norm_sub happrox.mem hu hne
    unfold LambdaOneAssumption at hAssump
    linarith
  have hint : ntruBabaiOutput q a b E = Fin.append m (b + c) := intToEuclidean_injective hwu
  funext i
  change ntruBabaiOutput q a b E (Fin.castAdd N i) = m i
  rw [hint, Fin.append_left]

end TheAttack

section Remarks

private theorem not_heuristicInequality_of_pow_two_rat {e a b : ℕ} (ha : 0 < a)
    (hineq : (7 : ℕ) ^ (2 * a) * 2 ^ (e * a) ≤ 20 ^ (2 * a) * 2 ^ (2 * e * b)) :
    ¬ HeuristicInequality (2 ^ e) ((a : ℝ) / (b : ℝ)) := by
  intro h
  unfold HeuristicInequality at h
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have h2a : (0 : ℕ) < 2 * a := by omega
  have h1 : ((2 ^ e : ℕ) : ℝ) ^ (1 / ((a : ℝ) / (b : ℝ))) <
      (7 / 20 : ℝ) * Real.sqrt ((2 ^ e : ℕ) : ℝ) := by
    have h035 : (0.35 : ℝ) = 7 / 20 := by norm_num
    rwa [h035] at h
  have hpow : (((2 ^ e : ℕ) : ℝ) ^ ((b : ℝ) / (a : ℝ))) ^ (2 * a) <
      ((7 / 20 : ℝ) * Real.sqrt ((2 ^ e : ℕ) : ℝ)) ^ (2 * a) := by
    have hdiv : 1 / ((a : ℝ) / (b : ℝ)) = (b : ℝ) / (a : ℝ) := one_div_div _ _
    rw [hdiv] at h1
    exact pow_lt_pow_left₀ h1 (by positivity) h2a.ne'
  have hlhs : (((2 ^ e : ℕ) : ℝ) ^ ((b : ℝ) / (a : ℝ))) ^ (2 * a) = (2 : ℝ) ^ (2 * e * b) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ) e,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    have hexp : (e : ℝ) * (((b : ℝ) / (a : ℝ)) * ((2 * a : ℕ) : ℝ)) = ((2 * e * b : ℕ) : ℝ) := by
      push_cast
      field_simp [haR.ne']
    rw [hexp, Real.rpow_natCast]
  have hrhs : ((7 / 20 : ℝ) * Real.sqrt ((2 ^ e : ℕ) : ℝ)) ^ (2 * a) =
      (7 / 20 : ℝ) ^ (2 * a) * (2 : ℝ) ^ (e * a) := by
    rw [mul_pow, show (Real.sqrt ((2 ^ e : ℕ) : ℝ)) ^ (2 * a) =
        (Real.sqrt ((2 ^ e : ℕ) : ℝ) ^ 2) ^ a by rw [pow_mul],
      Real.sq_sqrt (by positivity), Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  rw [hlhs, hrhs, div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hpow
  have hineqR : (7 : ℝ) ^ (2 * a) * (2 : ℝ) ^ (e * a) ≤
      (20 : ℝ) ^ (2 * a) * (2 : ℝ) ^ (2 * e * b) := by exact_mod_cast hineq
  linarith

/-- Remark 4.1 (`main.tex:414-416`): none of the parameter pairs `(q, y)` used in Examples 1–7
(`main.tex:393-413`) satisfies the heuristic inequality (\ref{heuristic_inequality}). -/
theorem remark4_1_examples_not_heuristicInequality :
    ¬ HeuristicInequality (2 ^ 8) (23 / 10) ∧
    ¬ HeuristicInequality (2 ^ 10) (23 / 10) ∧
    ¬ HeuristicInequality (2 ^ 10) (5 / 2) ∧
    ¬ HeuristicInequality (2 ^ 11) (5 / 2) ∧
    ¬ HeuristicInequality (2 ^ 13) (5 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact not_heuristicInequality_of_pow_two_rat (e := 8) (a := 23) (b := 10) (by omega)
      (by norm_num)
  · exact not_heuristicInequality_of_pow_two_rat (e := 10) (a := 23) (b := 10) (by omega)
      (by norm_num)
  · exact not_heuristicInequality_of_pow_two_rat (e := 10) (a := 5) (b := 2) (by omega)
      (by norm_num)
  · exact not_heuristicInequality_of_pow_two_rat (e := 11) (a := 5) (b := 2) (by omega)
      (by norm_num)
  · exact not_heuristicInequality_of_pow_two_rat (e := 13) (a := 5) (b := 2) (by omega)
      (by norm_num)

/-- Remark 4.3, distance bound (`main.tex:420-422`):
if `r_N = 0`, `p = 3` (so `m` is ternary), and `|E'_i - c_i| ≤ R` for all `i`,
then `‖V - E‖² ≤ N (1 + R²)`. -/
theorem remark_dist_sq_bound {N : ℕ} {m c E' : Fin N → ℤ} {R : ℝ}
    (hm : IsTernary m) (hE' : ∀ i : Fin N, |(E' i : ℝ) - (c i : ℝ)| ≤ R) :
    ‖intToEuclidean (Fin.append m c) - intToEuclidean (Fin.append (0 : Fin N → ℤ) E')‖ ^ 2 ≤
      (N : ℝ) * (1 + R ^ 2) := by
  rw [← map_sub, ← append_sub, sub_zero, norm_sq_intToEuclidean_append]
  have hmsum : ∑ i : Fin N, (m i : ℝ) ^ 2 ≤ (N : ℝ) := by
    calc
      ∑ i : Fin N, (m i : ℝ) ^ 2 ≤ ∑ _i : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by exact_mod_cast hm.sq_le_one i
      _ = (N : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hcsum : ∑ i : Fin N, ((c - E') i : ℝ) ^ 2 ≤ (N : ℝ) * R ^ 2 := by
    calc
      ∑ i : Fin N, ((c - E') i : ℝ) ^ 2
          = ∑ i : Fin N, ((E' i : ℝ) - (c i : ℝ)) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Pi.sub_apply, Int.cast_sub]
            ring
      _ ≤ ∑ _i : Fin N, R ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi := hE' i
            rw [← sq_abs ((E' i : ℝ) - (c i : ℝ))]
            exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = (N : ℝ) * R ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- Remark 4.3, logarithmic equivalence (`main.tex:423-424`):
for `N > 0`, `q > 0`, `y > 0`, and any `R : ℝ`,
`N (1 + R²) < (1/4) q^{2/y} ↔ y < 2 log₂(q) / (2 + log₂(N (1 + R²)))`. -/
theorem remark_y_bound_iff {N q : ℕ} (hN : 0 < N) (hq : 0 < q) {y R : ℝ} (hy : 0 < y) :
    (N : ℝ) * (1 + R ^ 2) < (1 / 4 : ℝ) * (q : ℝ) ^ (2 / y) ↔
      y < (2 * Real.logb 2 (q : ℝ)) / (2 + Real.logb 2 ((N : ℝ) * (1 + R ^ 2))) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNR_ge1 : (1 : ℝ) ≤ (N : ℝ) * (1 + R ^ 2) := by nlinarith [sq_nonneg R]
  have hNR_pos : (0 : ℝ) < (N : ℝ) * (1 + R ^ 2) := lt_of_lt_of_le zero_lt_one hNR_ge1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlogNR_nonneg : 0 ≤ Real.logb 2 ((N : ℝ) * (1 + R ^ 2)) :=
    Real.logb_nonneg (by norm_num) hNR_ge1
  have hD_pos : 0 < 2 + Real.logb 2 ((N : ℝ) * (1 + R ^ 2)) := by linarith
  have hrhs_pos : 0 < (1 / 4 : ℝ) * (q : ℝ) ^ (2 / y) := by positivity
  rw [← Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) hNR_pos hrhs_pos]
  have hlog_rhs : Real.logb 2 ((1 / 4 : ℝ) * (q : ℝ) ^ (2 / y)) =
      -2 + (2 / y) * Real.logb 2 (q : ℝ) := by
    rw [Real.logb_mul (by norm_num) (by positivity),
      show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_rpow_eq_mul_logb_of_pos hq_pos]
  rw [hlog_rhs, lt_div_iff₀ hD_pos]
  constructor
  · intro h
    have h1 : 2 + Real.logb 2 ((N : ℝ) * (1 + R ^ 2)) < (2 / y) * Real.logb 2 (q : ℝ) := by
      linarith
    have h2 := mul_lt_mul_of_pos_left h1 hy
    have hcancel : y * ((2 / y) * Real.logb 2 (q : ℝ)) = 2 * Real.logb 2 (q : ℝ) := by
      field_simp [hy.ne']
    linarith
  · intro h
    have h1 : 2 + Real.logb 2 ((N : ℝ) * (1 + R ^ 2)) < (2 / y) * Real.logb 2 (q : ℝ) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hy]
      linarith
    linarith

/-- Remark 4.3, CVP recovery corollary (`main.tex:420-425`):
under `r_N = 0`, `p = 3` (ternary `m`), `|E'_i - c_i| < R` for all `i`,
Assumption (\ref{assumption}), and `y < 2 log₂(q) / (2 + log₂(N (1 + R²)))`,
an exact CVP oracle on `(ℒ_a, (0_N, b + E'))` recovers `V = (m, c)` and the plaintext `m`. -/
theorem remark_message_recovery_of_y_lt {N : ℕ} (hN : 0 < N) {q : ℕ} (hq : 0 < q) {y R : ℝ}
    (hy : 0 < y) {a h r m e b c E' : Fin N → ℤ}
    (hAssump : LambdaOneAssumption q y a)
    (hm : IsTernary m)
    (he : IsNTRUEncryption 3 q h r m e)
    (hb : reduceMod q N (polyOfVec b) =
      reduceMod q N (polyOfVec a) * reduceMod q N (polyOfVec e))
    (hc : reduceMod q N (polyOfVec c) =
      -((3 : ConvRingMod q N) * reduceMod q N (polyOfVec a) *
        reduceMod q N (polyOfVec r) * reduceMod q N (polyOfVec h)))
    (hE' : ∀ i : Fin N, |(E' i : ℝ) - (c i : ℝ)| < R)
    (hy_lt : y < (2 * Real.logb 2 (q : ℝ)) / (2 + Real.logb 2 ((N : ℝ) * (1 + R ^ 2))))
    {w : EuclideanSpace ℝ (Fin (N + N))}
    (hw : CVP.IsSolution 1 (ntruLattice q a)
      (intToEuclidean (Fin.append (0 : Fin N → ℤ) E' + Fin.append (0 : Fin N → ℤ) b)) w) :
    w = intToEuclidean (Fin.append m (b + c)) ∧
      w - intToEuclidean (Fin.append (0 : Fin N → ℤ) b) = intToEuclidean (Fin.append m c) ∧
      ∀ i : Fin N, w (Fin.castAdd N i) = (m i : ℝ) := by
  have hdist_sq := remark_dist_sq_bound hm (fun i ↦ (hE' i).le)
  have hNR_lt : (N : ℝ) * (1 + R ^ 2) < (1 / 4 : ℝ) * (q : ℝ) ^ (2 / y) :=
    (remark_y_bound_iff hN hq hy).mpr hy_lt
  have hClose : ‖intToEuclidean (Fin.append m c) -
      intToEuclidean (Fin.append (0 : Fin N → ℤ) E')‖ < (1 / 2 : ℝ) * (q : ℝ) ^ (1 / y) := by
    have hsq_lt : ‖intToEuclidean (Fin.append m c) -
        intToEuclidean (Fin.append (0 : Fin N → ℤ) E')‖ ^ 2 <
        ((1 / 2 : ℝ) * (q : ℝ) ^ (1 / y)) ^ 2 := by
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hrhs : ((1 / 2 : ℝ) * (q : ℝ) ^ (1 / y)) ^ 2 = (1 / 4 : ℝ) * (q : ℝ) ^ (2 / y) := by
        rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (1 / y)), ← Real.rpow_mul hq0]
        ring_nf
      rw [hrhs]
      exact lt_of_le_of_lt hdist_sq hNR_lt
    have hpos : 0 ≤ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / y) := by positivity
    nlinarith [sq_nonneg (‖intToEuclidean (Fin.append m c) -
      intToEuclidean (Fin.append (0 : Fin N → ℤ) E')‖ - (1 / 2 : ℝ) * (q : ℝ) ^ (1 / y)),
      norm_nonneg (intToEuclidean (Fin.append m c) -
        intToEuclidean (Fin.append (0 : Fin N → ℤ) E'))]
  have hEq := attack_reduction_eq he hb hc
  obtain ⟨hwu, hsub⟩ := prop1 hN hAssump hEq hClose hw
  refine ⟨hwu, hsub, fun i ↦ ?_⟩
  rw [hwu, intToEuclidean_apply, Fin.append_left]

end Remarks

end Papers.arxiv_2203_09620
