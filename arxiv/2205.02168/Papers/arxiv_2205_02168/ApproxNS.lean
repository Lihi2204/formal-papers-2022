module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.Or
public import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
public import CslibFrontier.Computability.QueryComplexity.Threshold
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.GridCNFs
public import Papers.arxiv_2205_02168.ProofSystems
public import Papers.arxiv_2205_02168.SoLReduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Approximate Nullstellensatz Lower Bound for `SoPL_n` (Section 4.1–4.2)

This module proves Lemma 1 (`lem:apx-ns`, `main.tex:695-697`): every `(1/2)`-approximate
Nullstellensatz refutation of `SoPL_n` requires degree `Ω(√n)`.

## Main definitions
- `epsNS_sq_poly`, `epsNS_sq_step`: quadratic error reduction via `q(z) = z(2 - z)`.
- `orBool`: the `n`-bit Boolean `OR` function.
- `RowPerms`, `rowPerm`, `colActive`, `randSoPLInput`, `reroutePerms`: the depth-1 locally ideal
  randomized reduction `ℛ` (`main.tex:772-777`).
- `sinkPoly`, `rPoly`, `rIdeal`: randomized-reduction averaging polynomials (`main.tex:782-783`).

## Main results
- `epsNS_error_reduction`: reduces `(1/2)`-NS error to `1/100` at an `8×` factor in degree.
- `fact_or_approx_degree`: Fact 1 (`fact:or-deg`, Nisan–Szegedy 1994).
- `claim_locally_ideal_eq`: Claim 1 (`claim:1a`, `main.tex:786-792`).
- `lemma_apx_ns_sopl_on_rand` & `lemma_apx_ns_sopl`: Lemma 1 (`lem:apx-ns`, `main.tex:695-697`),
  proving `n ≤ 1536 * d ^ 2 + 16 * d + 4` whenever the `(1/2)`-NS identity holds on `randSoPLInput`
  (in particular for any `(1/2)`-NS refutation of `soplCNF n`).
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL Cslib.BitString Cslib.QueryComplexity

public section

/-! ## Error reduction for `ε`-approximate Nullstellensatz (`main.tex:687`) -/

/-- Polynomial-level quadratic error reduction `p_i ↦ p_i · (2 - ∑ p_j C̄_j)`. -/
public noncomputable def epsNS_sq_poly {V : Type*} (φ : CNF V)
    (poly : Fin φ.length → MvPolynomial V ℝ) : Fin φ.length → MvPolynomial V ℝ :=
  let S : MvPolynomial V ℝ := ∑ j : Fin φ.length, poly j * (φ.get j).toBoolPoly ℝ
  fun i => poly i * (MvPolynomial.C 2 - S)

public theorem epsNS_sq_poly_approx {V : Type*} (φ : CNF V)
    (poly : Fin φ.length → MvPolynomial V ℝ) {ε : ℝ} (x : V → Bool)
    (h : |(∑ i : Fin φ.length, MvPolynomial.eval (bitPoint x) (poly i * (φ.get i).toBoolPoly ℝ)) -
      1| ≤ ε) :
    |(∑ i : Fin φ.length,
        MvPolynomial.eval (bitPoint x) (epsNS_sq_poly φ poly i * (φ.get i).toBoolPoly ℝ)) - 1| ≤
      ε ^ 2 := by
  set S : MvPolynomial V ℝ := ∑ j : Fin φ.length, poly j * (φ.get j).toBoolPoly ℝ
  set s : ℝ := MvPolynomial.eval (bitPoint x) S
  have hs_eq : s = ∑ j : Fin φ.length,
      MvPolynomial.eval (bitPoint x) (poly j * (φ.get j).toBoolPoly ℝ) := by
    simp [s, S, map_sum]
  have hsum :
      (∑ i : Fin φ.length,
        MvPolynomial.eval (bitPoint x)
          (epsNS_sq_poly φ poly i * (φ.get i).toBoolPoly ℝ)) = s * (2 - s) := by
    have h1 : ∀ i : Fin φ.length,
        MvPolynomial.eval (bitPoint x)
          (epsNS_sq_poly φ poly i * (φ.get i).toBoolPoly ℝ) =
        MvPolynomial.eval (bitPoint x) (poly i * (φ.get i).toBoolPoly ℝ) * (2 - s) := by
      intro i
      dsimp only [epsNS_sq_poly]
      simp only [map_mul, map_sub, MvPolynomial.eval_C, s, S]
      ring
    simp_rw [h1]
    rw [← Finset.sum_mul, ← hs_eq]
  rw [hsum]
  have habs : |s * (2 - s) - 1| = |s - 1| ^ 2 := by
    have hring : s * (2 - s) - 1 = -((s - 1) ^ 2) := by ring
    rw [hring, abs_neg, abs_pow, sq_abs]
  rw [habs]
  have hε : |s - 1| ≤ ε := by rw [hs_eq]; exact h
  have hnn : 0 ≤ |s - 1| := abs_nonneg _
  nlinarith

public theorem epsNS_sq_poly_deg {V : Type*} (φ : CNF V)
    (poly : Fin φ.length → MvPolynomial V ℝ) {d : ℕ}
    (hd : ∀ i : Fin φ.length, poly i ≠ 0 → (poly i).totalDegree + (φ.get i).length ≤ d) :
    ∀ i : Fin φ.length, epsNS_sq_poly φ poly i ≠ 0 →
      (epsNS_sq_poly φ poly i).totalDegree + (φ.get i).length ≤ 2 * d := by
  intro i hi
  set S : MvPolynomial V ℝ := ∑ j : Fin φ.length, poly j * (φ.get j).toBoolPoly ℝ
  have hpi : poly i ≠ 0 := by
    intro h0
    apply hi
    simp [epsNS_sq_poly, h0]
  have hS_deg : S.totalDegree ≤ d := by
    refine le_trans (totalDegree_sum_le _ _) ?_
    rw [Finset.sup_le_iff]
    intro j _
    by_cases hpj : poly j = 0
    · simp [hpj]
    · have h1 := MvPolynomial.totalDegree_mul (poly j) ((φ.get j).toBoolPoly ℝ)
      have h2 := Clause.totalDegree_toBoolPoly_le (R := ℝ) (φ.get j)
      have h3 := hd j hpj
      omega
  have h2S_deg : (MvPolynomial.C (2 : ℝ) - S).totalDegree ≤ d := by
    refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
    simp only [MvPolynomial.totalDegree_C, zero_le, max_eq_right]
    exact hS_deg
  have hmul : (poly i * (MvPolynomial.C 2 - S)).totalDegree ≤
      (poly i).totalDegree + (MvPolynomial.C (2 : ℝ) - S).totalDegree :=
    MvPolynomial.totalDegree_mul _ _
  have hi_deg := hd i hpi
  change (poly i * (MvPolynomial.C 2 - S)).totalDegree + (φ.get i).length ≤ 2 * d
  omega

/-- One step of quadratic error reduction for `ε`-NS via `q(z) = z(2 - z)`. -/
public noncomputable def epsNS_sq_step {V : Type*} {φ : CNF V} {ε : ℝ}
    (π : EpsNSRefutation φ ε) : EpsNSRefutation φ (ε ^ 2) where
  poly := epsNS_sq_poly φ π.poly
  approx x := epsNS_sq_poly_approx φ π.poly x (π.approx x)

public theorem epsNS_sq_step_hasDegree {V : Type*} {φ : CNF V} {ε : ℝ} {d : ℕ}
    {π : EpsNSRefutation φ ε} (hd : π.HasDegree d) :
    (epsNS_sq_step π).HasDegree (2 * d) :=
  epsNS_sq_poly_deg φ π.poly hd

/-- Iterating quadratic error reduction 3 times reduces error `1/2` to `(1/2)^8 = 1/256 ≤ 1/100`
at an `8×` factor in degree. -/
public theorem epsNS_error_reduction {V : Type*} {φ : CNF V} {d : ℕ}
    (π : EpsNSRefutation φ (1 / 2)) (hd : π.HasDegree d) :
    ∃ π' : EpsNSRefutation φ (1 / 100), π'.HasDegree (8 * d) := by
  let π1 := epsNS_sq_step π
  let π2 := epsNS_sq_step π1
  let π3 := epsNS_sq_step π2
  refine ⟨⟨π3.poly, fun x => le_trans (π3.approx x) (by norm_num)⟩, ?_⟩
  have h1 : π1.HasDegree (2 * d) := epsNS_sq_step_hasDegree hd
  have h2 : π2.HasDegree (2 * (2 * d)) := epsNS_sq_step_hasDegree h1
  have h3 : π3.HasDegree (2 * (2 * (2 * d))) := epsNS_sq_step_hasDegree h2
  have h8 : 2 * (2 * (2 * d)) = 8 * d := by ring
  rw [h8] at h3
  exact h3

/-! ## Fact 1 (`fact:or-deg`, Nisan–Szegedy 1994) -/

/-- The `n`-bit Boolean `OR` function (`threshold n 1`). -/
@[expose] public def orBool (n : ℕ) (x : BitString n) : Bool :=
  threshold n 1 x

public theorem orBool_eq_true_iff {n : ℕ} (x : BitString n) :
    orBool n x = true ↔ ∃ i : Fin n, x i = true := by
  unfold orBool threshold weight
  simp [Finset.Nonempty]

public theorem orBool_eq_false_iff {n : ℕ} (x : BitString n) :
    orBool n x = false ↔ ∀ i : Fin n, x i = false := by
  rw [← Bool.not_eq_true, orBool_eq_true_iff]
  push Not
  simp only [Bool.not_eq_true]

/-- Fact 1 (`fact:or-deg`, `main.tex:701-703`, Nisan–Szegedy 1994): any `n`-variate real function
of degree at most `D` approximating `OR_n` within `1/3` satisfies `n ≤ 6 * D ^ 2`. -/
public theorem fact_or_approx_degree {n D : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) D)
    (happrox : ∀ x : BitString n, |p x - bitVal ℝ (orBool n x)| ≤ 1 / 3) :
    n ≤ 6 * D ^ 2 := by
  have hns := one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree hp
    (f := threshold n 1) happrox
  rw [blockSensitivity_threshold_one_right] at hns
  have hreal : (n : ℝ) ≤ 6 * (D : ℝ) ^ 2 := by linarith
  exact_mod_cast hreal

/-! ## Locally ideal randomized reduction `ℛ` and Claim 1 (`claim:1a`) -/

/-- Type of row-permutation tuples `π = (π_0, ..., π_{n-1})` with `π_0 = 1` (row 0 unpermuted). -/
public abbrev RowPerms (n : ℕ) := Fin (n - 1) → Equiv.Perm (Fin n)

/-- Row permutation at row `r : Fin n`: identity on row `0`, `π ⟨r - 1, _⟩` on rows `r ≥ 1`. -/
@[expose] public def rowPerm {n : ℕ} (π : RowPerms n) (r : Fin n) : Equiv.Perm (Fin n) :=
  if h : 0 < r.val then π ⟨r.val - 1, by omega⟩ else Equiv.refl (Fin n)

public theorem rowPerm_eq_dite {n : ℕ} (π : RowPerms n) (r : Fin n) :
    rowPerm π r = if h : 0 < r.val then π ⟨r.val - 1, by omega⟩ else Equiv.refl (Fin n) := rfl

/-- Column `c : Fin n` is active under `x : BitString (n - 1)` iff `c = 0` or `x (c - 1) = true`. -/
@[expose] public def colActive {n : ℕ} (x : BitString (n - 1)) (c : Fin n) : Bool :=
  if h : 0 < c.val then x ⟨c.val - 1, by omega⟩ else true

public theorem colActive_eq_dite {n : ℕ} (x : BitString (n - 1)) (c : Fin n) :
    colActive x c = if h : 0 < c.val then x ⟨c.val - 1, by omega⟩ else true := rfl

/-- Depth-1 randomized reduction `randSoPLInput n π x : GridVar n → Bool` (`main.tex:772-777`):
starts with straight vertical active paths down columns `{c : colActive x c = true}` (with
active last-row sinks pointing to column `0`, i.e., `some 0`) and permutes rows `1, ..., n - 1`
by `π`. -/
@[expose] public def randSoPLInput (n : ℕ) [NeZero n] (π : RowPerms n)
    (x : BitString (n - 1)) : GridVar n → Bool
  | (false, (r, j), t) =>
    let c := (rowPerm π r).symm j
    if colActive x c then
      let target : Fin n :=
        if hr : r.val + 1 < n then rowPerm π ⟨r.val + 1, hr⟩ c
        else ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
      bitOfNat (ptrBits n) (target.val + 1) t
    else false
  | (true, (r, j), t) =>
    let c := (rowPerm π r).symm j
    if hr : 0 < r.val then
      if colActive x c then
        let src : Fin n := rowPerm π ⟨r.val - 1, by omega⟩ c
        bitOfNat (ptrBits n) (src.val + 1) t
      else false
    else false

public theorem randSoPLInput_gridSucc {n : ℕ} [NeZero n] (π : RowPerms n)
    (x : BitString (n - 1)) (r j : Fin n) :
    gridSucc (randSoPLInput n π x) (r, j) =
      let c := (rowPerm π r).symm j
      if colActive x c then
        some (if hr : r.val + 1 < n then rowPerm π ⟨r.val + 1, hr⟩ c
              else ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩)
      else none := by
  simp only [gridSucc_eq_decodeOpt]
  dsimp only [randSoPLInput]
  set c := (rowPerm π r).symm j
  by_cases hc : colActive x c = true
  · simp only [hc, ↓reduceIte]
    exact decodeOpt_encodeOpt (lt_two_pow_ptrBits n) (some _)
  · simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact decodeOpt_encodeOpt (lt_two_pow_ptrBits n) none

public theorem randSoPLInput_gridPred {n : ℕ} [NeZero n] (π : RowPerms n)
    (x : BitString (n - 1)) (r j : Fin n) :
    gridPred (randSoPLInput n π x) (r, j) =
      let c := (rowPerm π r).symm j
      if hr : 0 < r.val then
        if colActive x c then some (rowPerm π ⟨r.val - 1, by omega⟩ c) else none
      else none := by
  simp only [gridPred_eq_decodeOpt]
  dsimp only [randSoPLInput]
  set c := (rowPerm π r).symm j
  by_cases hr : 0 < r.val
  · simp only [hr, ↓reduceDIte]
    by_cases hc : colActive x c = true
    · simp only [hc, ↓reduceIte]
      exact decodeOpt_encodeOpt (lt_two_pow_ptrBits n) (some _)
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact decodeOpt_encodeOpt (lt_two_pow_ptrBits n) none
  · simp only [hr, ↓reduceDIte]
    exact decodeOpt_encodeOpt (lt_two_pow_ptrBits n) none

public theorem randSoPLInput_gridActive_iff {n : ℕ} [NeZero n] (π : RowPerms n)
    (x : BitString (n - 1)) (r j : Fin n) :
    gridActive (randSoPLInput n π x) (r, j) ↔ colActive x ((rowPerm π r).symm j) = true := by
  simp only [gridActive_iff]
  by_cases hr : r.val + 1 < n
  · simp only [hr, ↓reduceDIte]
    rw [randSoPLInput_gridSucc]
    set c := (rowPerm π r).symm j
    by_cases hc : colActive x c = true
    · simp only [hc, ↓reduceIte, hr, ↓reduceDIte]
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      refine ⟨rowPerm π ⟨r.val + 1, hr⟩ c, rfl, ?_⟩
      rw [randSoPLInput_gridPred]
      have hpos : 0 < r.val + 1 := Nat.succ_pos r.val
      simp only [hpos, ↓reduceDIte, Equiv.symm_apply_apply, hc, ↓reduceIte]
      have hprev : (⟨r.val + 1 - 1, by have := r.isLt; omega⟩ : Fin n) = r :=
        Fin.ext rfl
      rw [hprev, Equiv.apply_symm_apply]
    · simp [hc]
  · simp only [hr, ↓reduceDIte]
    rw [randSoPLInput_gridSucc]
    by_cases hc : colActive x ((rowPerm π r).symm j) = true <;> simp [hc]

/-- On `randSoPLInput n π x`, the ONLY `SoPL_n` solutions are the active sinks on the last row,
corresponding to `{ rowPerm π last c : colActive x c = true }`. -/
public theorem randSoPLInput_soplRel_iff {n : ℕ} [NeZero n] (π : RowPerms n)
    (x : BitString (n - 1)) (u : Fin n × Fin n) :
    soplRel (randSoPLInput n π x) u ↔
      u.1.val + 1 = n ∧ colActive x ((rowPerm π u.1).symm u.2) = true := by
  constructor
  · intro hsol
    rcases hsol with ⟨hu1, hu2, hna⟩ | ⟨hulast, hact⟩ | ⟨hna, hpos, a, hp, hs⟩
    · exfalso
      apply hna
      rw [randSoPLInput_gridActive_iff]
      have h0 : u.1.val = 0 := hu1
      simp [rowPerm, h0, colActive, hu2]
    · exact ⟨hulast, (randSoPLInput_gridActive_iff π x u.1 u.2).mp hact⟩
    · exfalso
      rw [randSoPLInput_gridPred] at hp
      simp only [hpos, ↓reduceDIte] at hp
      by_cases hc : colActive x ((rowPerm π u.1).symm u.2) = true
      · exact hna ((randSoPLInput_gridActive_iff π x u.1 u.2).mpr hc)
      · simp [hc] at hp
  · rintro ⟨hulast, hc⟩
    exact Or.inr (Or.inl ⟨hulast, (randSoPLInput_gridActive_iff π x u.1 u.2).mpr hc⟩)

/-- Every coordinate `x ↦ bitVal ℝ (randSoPLInput n π x v)` has Boolean degree at most `1`. -/
public theorem randSoPLInput_mem_lowDegree_one {n : ℕ} [NeZero n] (π : RowPerms n)
    (v : GridVar n) :
    (fun x : BitString (n - 1) => bitVal ℝ (randSoPLInput n π x v)) ∈
      lowDegree ℝ (Fin (n - 1)) 1 := by
  rcases v with ⟨isPred, ⟨r, j⟩, t⟩
  set c := (rowPerm π r).symm j
  cases isPred with
  | false =>
    dsimp only [randSoPLInput]
    by_cases hc0 : 0 < c.val
    · by_cases hbit : bitOfNat (ptrBits n)
          ((if hr : r.val + 1 < n then rowPerm π ⟨r.val + 1, hr⟩ c
            else ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).val + 1) t = true
      · have heq : (fun x : BitString (n - 1) =>
            bitVal ℝ (if colActive x c = true then
              bitOfNat (ptrBits n) ((if hr : r.val + 1 < n then rowPerm π ⟨r.val + 1, hr⟩ c
                else ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).val + 1) t else false)) =
            (fun x : BitString (n - 1) => bitVal ℝ (x ⟨c.val - 1, by omega⟩)) := by
          funext x
          simp only [colActive, hc0, ↓reduceDIte, hbit]
          cases x ⟨c.val - 1, by omega⟩ <;> rfl
        rw [heq]
        exact bitVal_mem_lowDegree (R := ℝ) (⟨c.val - 1, by omega⟩ : Fin (n - 1))
      · simp only [Bool.not_eq_true] at hbit
        have heq : (fun x : BitString (n - 1) =>
            bitVal ℝ (if colActive x c = true then
              bitOfNat (ptrBits n) ((if hr : r.val + 1 < n then rowPerm π ⟨r.val + 1, hr⟩ c
                else ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).val + 1) t else false)) =
            (fun _ => (0 : ℝ)) := by
          funext x
          rw [hbit]
          simp [bitVal]
        rw [heq]
        exact const_mem_lowDegree 1 0
    · have heq : (fun x : BitString (n - 1) =>
          bitVal ℝ (if colActive x c = true then
            bitOfNat (ptrBits n) ((if hr : r.val + 1 < n then rowPerm π ⟨r.val + 1, hr⟩ c
              else ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).val + 1) t else false)) =
          (fun _ => bitVal ℝ (bitOfNat (ptrBits n)
            ((if hr : r.val + 1 < n then rowPerm π ⟨r.val + 1, hr⟩ c
              else ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).val + 1) t)) := by
        funext x
        simp [colActive, hc0]
      rw [heq]
      exact const_mem_lowDegree 1 _
  | true =>
    dsimp only [randSoPLInput]
    by_cases hr : 0 < r.val
    · simp only [hr, ↓reduceDIte]
      by_cases hc0 : 0 < c.val
      · by_cases hbit :
            bitOfNat (ptrBits n) ((rowPerm π ⟨r.val - 1, by omega⟩ c).val + 1) t = true
        · have heq : (fun x : BitString (n - 1) =>
              bitVal ℝ (if colActive x c = true then
                bitOfNat (ptrBits n) ((rowPerm π ⟨r.val - 1, by omega⟩ c).val + 1) t
                else false)) =
              (fun x : BitString (n - 1) => bitVal ℝ (x ⟨c.val - 1, by omega⟩)) := by
            funext x
            simp only [colActive, hc0, ↓reduceDIte, hbit]
            cases x ⟨c.val - 1, by omega⟩ <;> rfl
          rw [heq]
          exact bitVal_mem_lowDegree (R := ℝ) (⟨c.val - 1, by omega⟩ : Fin (n - 1))
        · simp only [Bool.not_eq_true] at hbit
          have heq : (fun x : BitString (n - 1) =>
              bitVal ℝ (if colActive x c = true then
                bitOfNat (ptrBits n) ((rowPerm π ⟨r.val - 1, by omega⟩ c).val + 1) t
                else false)) =
              (fun _ => (0 : ℝ)) := by
            funext x
            simp [hbit, bitVal]
          rw [heq]
          exact const_mem_lowDegree 1 0
      · have heq : (fun x : BitString (n - 1) =>
            bitVal ℝ (if colActive x c = true then
              bitOfNat (ptrBits n) ((rowPerm π ⟨r.val - 1, by omega⟩ c).val + 1) t
              else false)) =
            (fun _ => bitVal ℝ (bitOfNat (ptrBits n)
              ((rowPerm π ⟨r.val - 1, by omega⟩ c).val + 1) t)) := by
          funext x
          simp [colActive, hc0]
        rw [heq]
        exact const_mem_lowDegree 1 _
    · simp only [hr, ↓reduceDIte]
      exact const_mem_lowDegree 1 _

/-- Evaluating any degree-`≤ k` polynomial on `randSoPLInput n π x` lies in `lowDegree ℝ _ k`. -/
public theorem eval_randSoPLInput_mem_lowDegree {n k : ℕ} [NeZero n] (π : RowPerms n)
    {p : MvPolynomial (GridVar n) ℝ} (hp : p.totalDegree ≤ k) :
    (fun x : BitString (n - 1) => MvPolynomial.eval (bitPoint (randSoPLInput n π x)) p) ∈
      lowDegree ℝ (Fin (n - 1)) k := by
  classical
  have hsum :
      (fun x : BitString (n - 1) => MvPolynomial.eval (bitPoint (randSoPLInput n π x)) p) =
      ∑ m ∈ p.support,
        (fun x : BitString (n - 1) =>
          p.coeff m * ∏ v ∈ m.support, bitPoint (randSoPLInput n π x) v ^ m v) := by
    funext x
    rw [MvPolynomial.eval_eq, Finset.sum_apply]
  rw [hsum]
  refine sum_mem_lowDegree p.support fun m hm => ?_
  have hmdeg : m.sum (fun _ e => e) ≤ k := le_trans (MvPolynomial.le_totalDegree hm) hp
  have hprod :
      (fun x : BitString (n - 1) =>
        ∏ v ∈ m.support, (bitVal ℝ (randSoPLInput n π x v) : ℝ) ^ m v) ∈
      lowDegree ℝ (Fin (n - 1)) (m.support.card * 1) := by
    have hpow : ∀ v ∈ m.support,
        (fun x : BitString (n - 1) => (bitVal ℝ (randSoPLInput n π x v) : ℝ) ^ m v) =
        (fun x : BitString (n - 1) => bitVal ℝ (randSoPLInput n π x v)) := by
      intro v hv
      funext x
      have hpos : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
      cases randSoPLInput n π x v <;> simp [bitVal, zero_pow hpos]
    have hfn :
        (fun x : BitString (n - 1) =>
          ∏ v ∈ m.support, (bitVal ℝ (randSoPLInput n π x v) : ℝ) ^ m v) =
        ∏ v ∈ m.support, (fun x : BitString (n - 1) => bitVal ℝ (randSoPLInput n π x v)) := by
      funext x
      rw [Finset.prod_apply]
      refine Finset.prod_congr rfl fun v hv => congrFun (hpow v hv) x
    rw [hfn]
    exact prod_mem_lowDegree m.support fun v _ => randSoPLInput_mem_lowDegree_one π v
  have hcard : m.support.card * 1 ≤ k := by
    calc m.support.card * 1 = ∑ _ ∈ m.support, 1 := by simp
      _ ≤ ∑ v ∈ m.support, m v :=
        Finset.sum_le_sum fun v hv => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
      _ ≤ k := hmdeg
  have hprod' := lowDegree_mono hcard hprod
  have hconst : (fun _ : BitString (n - 1) => p.coeff m) ∈
      lowDegree ℝ (Fin (n - 1)) 0 := const_mem_lowDegree 0 _
  have hmul := mul_mem_lowDegree hconst hprod'
  rw [zero_add] at hmul
  exact hmul

/-- Reroute a row-permutation tuple `π` by composing rows `r ≥ i + 1` on the right with `σ`. -/
public def reroutePerms {n : ℕ} (π : RowPerms n) (i : ℕ) (σ : Equiv.Perm (Fin n)) : RowPerms n :=
  fun r => if i ≤ r.val then π r * σ else π r

public theorem rowPerm_reroute_le {n : ℕ} (π : RowPerms n) (i : ℕ) (σ : Equiv.Perm (Fin n))
    {r : Fin n} (hr : r.val ≤ i) :
    rowPerm (reroutePerms π i σ) r = rowPerm π r := by
  unfold rowPerm reroutePerms
  split_ifs with h1 h2 <;> try rfl
  dsimp only at h2
  omega

public theorem rowPerm_reroute_gt {n : ℕ} (π : RowPerms n) (i : ℕ) (σ : Equiv.Perm (Fin n))
    {r : Fin n} (hr : i < r.val) :
    rowPerm (reroutePerms π i σ) r = rowPerm π r * σ := by
  unfold rowPerm reroutePerms
  have hpos : 0 < r.val := by omega
  have hge : i ≤ r.val - 1 := by omega
  simp [hpos, hge]

/-- If `σ` preserves active columns (`colActive x (σ c) = colActive x c`), then rerouting at
boundary `(i, i + 1)` leaves EVERY bit of `randSoPLInput` outside rows `{i, i + 1}` unchanged. -/
public theorem randSoPLInput_reroute_eq {n : ℕ} [NeZero n] (π : RowPerms n)
    {x : BitString (n - 1)} {i : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ c : Fin n, colActive x (σ c) = colActive x c)
    {v : GridVar n} (hv1 : v.2.1.1.val ≠ i) (hv2 : v.2.1.1.val ≠ i + 1) :
    randSoPLInput n (reroutePerms π i σ) x v = randSoPLInput n π x v := by
  rcases v with ⟨isPred, ⟨r, j⟩, t⟩
  dsimp only at hv1 hv2
  have hσ_symm : ∀ c : Fin n, colActive x (σ.symm c) = colActive x c := by
    intro c
    have := hσ (σ.symm c)
    simpa using this.symm
  cases isPred with
  | false =>
    dsimp only [randSoPLInput]
    by_cases hlt : r.val < i
    · have hr1 : rowPerm (reroutePerms π i σ) r = rowPerm π r :=
        rowPerm_reroute_le π i σ (by omega)
      rw [hr1]
      split_ifs with hc hr
      · have hr2 : rowPerm (reroutePerms π i σ) ⟨r.val + 1, hr⟩ = rowPerm π ⟨r.val + 1, hr⟩ :=
          rowPerm_reroute_le π i σ (by dsimp; omega)
        rw [hr2]
      · rfl
      · rfl
    · have hgt : i + 1 < r.val := by omega
      have hr1 : rowPerm (reroutePerms π i σ) r = rowPerm π r * σ :=
        rowPerm_reroute_gt π i σ (by omega)
      have hsymm : (rowPerm π r * σ).symm j = σ.symm ((rowPerm π r).symm j) := by
        simp [Equiv.Perm.mul_def]
      rw [hr1, hsymm, hσ_symm]
      split_ifs with hc hr
      · have hr2 : rowPerm (reroutePerms π i σ) ⟨r.val + 1, hr⟩ =
            rowPerm π ⟨r.val + 1, hr⟩ * σ :=
          rowPerm_reroute_gt π i σ (by dsimp; omega)
        rw [hr2]
        simp [Equiv.Perm.mul_def]
      · rfl
      · rfl
  | true =>
    dsimp only [randSoPLInput]
    by_cases hlt : r.val < i
    · have hr1 : rowPerm (reroutePerms π i σ) r = rowPerm π r :=
        rowPerm_reroute_le π i σ (by omega)
      rw [hr1]
      split_ifs with hr hc
      · have hr2 : rowPerm (reroutePerms π i σ) ⟨r.val - 1, by omega⟩ =
            rowPerm π ⟨r.val - 1, by omega⟩ :=
          rowPerm_reroute_le π i σ (by dsimp; omega)
        rw [hr2]
      · rfl
      · rfl
    · have hgt : i + 1 < r.val := by omega
      have hr1 : rowPerm (reroutePerms π i σ) r = rowPerm π r * σ :=
        rowPerm_reroute_gt π i σ (by omega)
      have hsymm : (rowPerm π r * σ).symm j = σ.symm ((rowPerm π r).symm j) := by
        simp [Equiv.Perm.mul_def]
      rw [hr1, hsymm, hσ_symm]
      split_ifs with hr hc
      · have hr2 : rowPerm (reroutePerms π i σ) ⟨r.val - 1, by omega⟩ =
            rowPerm π ⟨r.val - 1, by omega⟩ * σ :=
          rowPerm_reroute_gt π i σ (by dsimp; omega)
        rw [hr2]
        simp [Equiv.Perm.mul_def]
      · rfl
      · rfl

/-- Given a set `S : Finset (GridVar n)` with `2 * S.card + 4 ≤ n`, there exists `i` with
`1 ≤ i` and `i + 1 ≤ n - 2` such that NO variable in `S` lies on row `i` or `i + 1`. -/
public theorem exists_unread_consecutive_rows {n : ℕ} (S : Finset (GridVar n))
    (hS : 2 * S.card + 4 ≤ n) :
    ∃ i : ℕ, 1 ≤ i ∧ i + 1 ≤ n - 2 ∧ ∀ v ∈ S, v.2.1.1.val ≠ i ∧ v.2.1.1.val ≠ i + 1 := by
  let pairIdx : GridVar n → ℕ := fun v => (v.2.1.1.val - 1) / 2
  have hlt : (S.image pairIdx).card < (Finset.range (S.card + 1)).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt Finset.card_image_le (Nat.lt_succ_self _)
  obtain ⟨t, ht_range, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_range] at ht_range
  refine ⟨2 * t + 1, by omega, by omega, fun v hv => ?_⟩
  constructor <;> intro heq <;> apply ht_not <;>
    exact Finset.mem_image.mpr ⟨v, hv, by dsimp [pairIdx]; omega⟩

/-- The polynomial `q(y, j)` summing `poly idx * C̄_idx` over all active-sink clauses for
last-row column `j`. -/
public noncomputable def sinkPoly {n : ℕ} [NeZero n]
    (poly : Fin (soplCNF n).length → MvPolynomial (GridVar n) ℝ) (j : Fin n) :
    MvPolynomial (GridVar n) ℝ :=
  ∑ idx ∈ soplSinkIndices n j, poly idx * ((soplCNF n).get idx).toBoolPoly ℝ

/-- The polynomial `r(x) = E_π[q(y_π(x), π_{n-1}(0))]` (`main.tex:782`). -/
public noncomputable def rPoly {n : ℕ} [NeZero n]
    (poly : Fin (soplCNF n).length → MvPolynomial (GridVar n) ℝ) (x : BitString (n - 1)) : ℝ :=
  let last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one⟩
  let z : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  ((Fintype.card (RowPerms n) : ℝ))⁻¹ *
    ∑ ρ : RowPerms n,
      MvPolynomial.eval (bitPoint (randSoPLInput n ρ x)) (sinkPoly poly (rowPerm ρ last z))

/-- The ideal average `r'(x) = E_π[(1 / |Sol(y_π(x))|) ∑_{j ∈ Sol} q(y_π(x), j)]`
(`main.tex:783`). -/
public noncomputable def rIdeal {n : ℕ} [NeZero n]
    (poly : Fin (soplCNF n).length → MvPolynomial (GridVar n) ℝ) (x : BitString (n - 1)) : ℝ :=
  let last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one⟩
  let A : Finset (Fin n) := Finset.univ.filter fun c => colActive x c = true
  ((Fintype.card (RowPerms n) : ℝ) * (A.card : ℝ))⁻¹ *
    ∑ ρ : RowPerms n, ∑ c ∈ A,
      MvPolynomial.eval (bitPoint (randSoPLInput n ρ x)) (sinkPoly poly (rowPerm ρ last c))

/-- Claim 1 (`claim:1a`, `main.tex:786-792`): if the multiplier family has degree `≤ k` with
`2 * k + 4 ≤ n`, then `r(x) = r'(x)` for all `x ∈ {0, 1}^{n-1}`. -/
public theorem claim_locally_ideal_eq {n k : ℕ} [NeZero n]
    (poly : Fin (soplCNF n).length → MvPolynomial (GridVar n) ℝ)
    (hk : ∀ idx : Fin (soplCNF n).length,
      poly idx ≠ 0 → (poly idx).totalDegree + ((soplCNF n).get idx).length ≤ k)
    (hkn : 2 * k + 4 ≤ n) (x : BitString (n - 1)) :
    rPoly poly x = rIdeal poly x := by
  classical
  let last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one⟩
  let z : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let A : Finset (Fin n) := Finset.univ.filter fun c => colActive x c = true
  have hzA : z ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [colActive, z]⟩
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨z, hzA⟩)
  have hGpos : (0 : ℝ) < (Fintype.card (RowPerms n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hmon_inv : ∀ (j c : Fin n), c ∈ A →
      ∀ (m : GridVar n →₀ ℕ), m.sum (fun _ e => e) ≤ k →
      (∑ ρ : RowPerms n,
        if rowPerm ρ last z = j then
          ∏ v ∈ m.support, (bitPoint (randSoPLInput n ρ x) v : ℝ) ^ m v
        else 0) =
      (∑ ρ : RowPerms n,
        if rowPerm ρ last c = j then
          ∏ v ∈ m.support, (bitPoint (randSoPLInput n ρ x) v : ℝ) ^ m v
        else 0) := by
    intro j c hcA m hmdeg
    have hcard_m : 2 * m.support.card + 4 ≤ n := by
      have h1 : m.support.card ≤ m.sum (fun _ e => e) := by
        calc m.support.card = ∑ _ ∈ m.support, 1 := by simp
          _ ≤ ∑ v ∈ m.support, m v :=
            Finset.sum_le_sum fun v hv => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
      omega
    obtain ⟨i, hi1, hi2, hunread⟩ := exists_unread_consecutive_rows m.support hcard_m
    let σ : Equiv.Perm (Fin n) := Equiv.swap z c
    have hσ_act : ∀ a : Fin n, colActive x (σ a) = colActive x a := by
      intro a
      by_cases haz : a = z
      · subst haz
        simp only [σ, Equiv.swap_apply_left]
        have hc' := (Finset.mem_filter.mp hcA).2
        have hz' := (Finset.mem_filter.mp hzA).2
        rw [hc', hz']
      · by_cases hac : a = c
        · subst hac
          simp only [σ, Equiv.swap_apply_right]
          have hc' := (Finset.mem_filter.mp hcA).2
          have hz' := (Finset.mem_filter.mp hzA).2
          rw [hc', hz']
        · simp [σ, Equiv.swap_apply_of_ne_of_ne haz hac]
    have hinv : Function.Involutive (fun ρ : RowPerms n => reroutePerms ρ i σ) := by
      intro ρ
      funext r
      dsimp only [reroutePerms]
      split_ifs
      · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
      · rfl
    let e : RowPerms n ≃ RowPerms n := hinv.toPerm _
    refine Finset.sum_equiv e (fun _ => by simp) fun ρ _ => ?_
    have hlast_gt : i < last.val := by dsimp [last]; omega
    have hperm_last : rowPerm (e ρ) last c = rowPerm ρ last z := by
      change rowPerm (reroutePerms ρ i σ) last c = rowPerm ρ last z
      rw [rowPerm_reroute_gt ρ i σ hlast_gt]
      simp [Equiv.Perm.mul_def, σ]
    rw [hperm_last]
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    have hnv := hunread v hv
    have heq := randSoPLInput_reroute_eq ρ hσ_act hnv.1 hnv.2
    change (bitPoint (randSoPLInput n ρ x) v : ℝ) ^ m v =
      (bitPoint (randSoPLInput n (reroutePerms ρ i σ) x) v : ℝ) ^ m v
    simp only [bitPoint]
    rw [heq]
  have hpoly_inv : ∀ (j c : Fin n), c ∈ A →
      (∑ ρ : RowPerms n,
        if rowPerm ρ last z = j then
          MvPolynomial.eval (bitPoint (randSoPLInput n ρ x)) (sinkPoly poly j)
        else 0) =
      (∑ ρ : RowPerms n,
        if rowPerm ρ last c = j then
          MvPolynomial.eval (bitPoint (randSoPLInput n ρ x)) (sinkPoly poly j)
        else 0) := by
    intro j c hcA
    have hdeg_sink : (sinkPoly poly j).totalDegree ≤ k := by
      unfold sinkPoly
      refine le_trans (totalDegree_sum_le _ _) ?_
      rw [Finset.sup_le_iff]
      intro idx _
      by_cases h0 : poly idx = 0
      · simp [h0]
      · have h1 := MvPolynomial.totalDegree_mul (poly idx) (((soplCNF n).get idx).toBoolPoly ℝ)
        have h2 := Clause.totalDegree_toBoolPoly_le (R := ℝ) ((soplCNF n).get idx)
        have h3 := hk idx h0
        omega
    have hexpand : ∀ (col : Fin n),
        (∑ ρ : RowPerms n,
          if rowPerm ρ last col = j then
            MvPolynomial.eval (bitPoint (randSoPLInput n ρ x)) (sinkPoly poly j)
          else 0) =
        ∑ m ∈ (sinkPoly poly j).support, (sinkPoly poly j).coeff m *
          (∑ ρ : RowPerms n,
            if rowPerm ρ last col = j then
              ∏ v ∈ m.support, (bitPoint (randSoPLInput n ρ x) v : ℝ) ^ m v
            else 0) := by
      intro col
      simp_rw [MvPolynomial.eval_eq]
      have hite : ∀ ρ : RowPerms n,
          (if rowPerm ρ last col = j then
            ∑ m ∈ (sinkPoly poly j).support, (sinkPoly poly j).coeff m *
              ∏ v ∈ m.support, (bitPoint (randSoPLInput n ρ x) v : ℝ) ^ m v
          else 0) =
          ∑ m ∈ (sinkPoly poly j).support,
            if rowPerm ρ last col = j then
              (sinkPoly poly j).coeff m *
                ∏ v ∈ m.support, (bitPoint (randSoPLInput n ρ x) v : ℝ) ^ m v
            else 0 := by
        intro ρ
        split_ifs <;> simp
      simp_rw [hite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      split_ifs <;> ring
    rw [hexpand z, hexpand c]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hmon_inv j c hcA m (le_trans (MvPolynomial.le_totalDegree hm) hdeg_sink)]
  have hcol_eq : ∀ c ∈ A,
      (∑ ρ : RowPerms n,
        MvPolynomial.eval (bitPoint (randSoPLInput n ρ x)) (sinkPoly poly (rowPerm ρ last z))) =
      (∑ ρ : RowPerms n,
        MvPolynomial.eval (bitPoint (randSoPLInput n ρ x)) (sinkPoly poly (rowPerm ρ last c))) := by
    intro c hcA
    have hsplit : ∀ col : Fin n,
        (∑ ρ : RowPerms n,
          MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
            (sinkPoly poly (rowPerm ρ last col))) =
        ∑ j : Fin n, ∑ ρ : RowPerms n,
          if rowPerm ρ last col = j then
            MvPolynomial.eval (bitPoint (randSoPLInput n ρ x)) (sinkPoly poly j)
          else 0 := by
      intro col
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_eq_single (rowPerm ρ last col)]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsplit z, hsplit c]
    exact Finset.sum_congr rfl fun j _ => hpoly_inv j c hcA
  unfold rPoly rIdeal
  dsimp only
  change ((Fintype.card (RowPerms n) : ℝ))⁻¹ *
      (∑ ρ : RowPerms n,
        MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
          (sinkPoly poly (rowPerm ρ last z))) =
    ((Fintype.card (RowPerms n) : ℝ) * (A.card : ℝ))⁻¹ *
      (∑ ρ : RowPerms n, ∑ c ∈ A,
        MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
          (sinkPoly poly (rowPerm ρ last c)))
  have hsum_A :
      (∑ ρ : RowPerms n, ∑ c ∈ A,
        MvPolynomial.eval (bitPoint (randSoPLInput n ρ x)) (sinkPoly poly (rowPerm ρ last c))) =
      (A.card : ℝ) *
        (∑ ρ : RowPerms n,
          MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
            (sinkPoly poly (rowPerm ρ last z))) := by
    rw [Finset.sum_comm]
    calc (∑ c ∈ A, ∑ ρ : RowPerms n,
            MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
              (sinkPoly poly (rowPerm ρ last c)))
        = ∑ _ ∈ A, ∑ ρ : RowPerms n,
            MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
              (sinkPoly poly (rowPerm ρ last z)) :=
          Finset.sum_congr rfl fun c hc => (hcol_eq c hc).symm
      _ = (A.card : ℝ) * _ := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_A]
  have hAne : (A.card : ℝ) ≠ 0 := ne_of_gt hApos
  have hGne : (Fintype.card (RowPerms n) : ℝ) ≠ 0 := ne_of_gt hGpos
  field_simp

/-- Evaluation of `rIdeal`: whenever `poly` satisfies the `ε`-NS condition on `randSoPLInput n ρ x`
for all `ρ`, `rIdeal poly x` is within `ε / |A(x)|` of `1 / |A(x)|`. -/
public theorem rIdeal_approx {n : ℕ} [NeZero n] {ε : ℝ}
    (poly : Fin (soplCNF n).length → MvPolynomial (GridVar n) ℝ)
    (x : BitString (n - 1))
    (happrox : ∀ ρ : RowPerms n,
      |(∑ idx : Fin (soplCNF n).length,
          MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
            (poly idx * ((soplCNF n).get idx).toBoolPoly ℝ)) - 1| ≤ ε) :
    let m : ℝ := ((Finset.univ.filter fun c : Fin n => colActive x c = true).card : ℝ)
    |rIdeal poly x - m⁻¹| ≤ ε * m⁻¹ := by
  classical
  let last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one⟩
  let z : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let A : Finset (Fin n) := Finset.univ.filter fun c => colActive x c = true
  have hzA : z ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [colActive, z]⟩
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨z, hzA⟩)
  have hGpos : (0 : ℝ) < (Fintype.card (RowPerms n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hinner : ∀ ρ : RowPerms n,
      (∑ c ∈ A, MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
        (sinkPoly poly (rowPerm ρ last c))) =
      ∑ idx : Fin (soplCNF n).length,
        MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
          (poly idx * ((soplCNF n).get idx).toBoolPoly ℝ) := by
    intro ρ
    let y := randSoPLInput n ρ x
    have hdisj : Set.PairwiseDisjoint (A : Set (Fin n))
        (fun c => soplSinkIndices n (rowPerm ρ last c)) := by
      intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro idx h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨k₁, hk₁⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨k₂, hk₂⟩
      have heq : soplActiveSinkClause n (rowPerm ρ last c₁) k₁ =
          soplActiveSinkClause n (rowPerm ρ last c₂) k₂ := hk₁.symm.trans hk₂
      have hpb : 0 < ptrBits n := by
        simp only [ptrBits_eq_clog]
        have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
        exact Nat.clog_pos (by decide) (by omega)
      have hlen : 0 < (soplActiveSinkClause n (rowPerm ρ last c₁) k₁).length := by
        simp [soplActiveSinkClause_eq_blockNeClause, blockNeClause_eq_map, hpb]
      have hget :
          (soplActiveSinkClause n (rowPerm ρ last c₁) k₁)[0]'hlen =
          (soplActiveSinkClause n (rowPerm ρ last c₂) k₂)[0]'(by rwa [← heq]) := by
        simp [heq]
      simp only [soplActiveSinkClause_eq_blockNeClause, blockNeClause_eq_map, List.getElem_map,
        List.getElem_finRange, Prod.mk.injEq] at hget
      have hj := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hget.1).2).1).2
      exact hne ((rowPerm ρ last).injective hj)
    have hbi :
        (∑ c ∈ A, MvPolynomial.eval (bitPoint y) (sinkPoly poly (rowPerm ρ last c))) =
        ∑ idx ∈ A.biUnion (fun c => soplSinkIndices n (rowPerm ρ last c)),
          MvPolynomial.eval (bitPoint y) (poly idx * ((soplCNF n).get idx).toBoolPoly ℝ) := by
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [sinkPoly, map_sum]
    rw [hbi]
    refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hnotmem => ?_
    have honly : ∀ u : Fin n × Fin n, soplRel y u → u.1.val + 1 = n ∧ gridActive y u := by
      intro u hu
      have h := (randSoPLInput_soplRel_iff ρ x u).mp hu
      exact ⟨h.1, (randSoPLInput_gridActive_iff ρ x u.1 u.2).mpr h.2⟩
    have hsat : ((soplCNF n).get idx).eval y = true := by
      by_cases hs : ∃ j : Fin n, idx ∈ soplSinkIndices n j
      · rcases hs with ⟨j, hj⟩
        rcases (Finset.mem_filter.mp hj).2 with ⟨k, hk⟩
        rw [hk]
        simp only [soplActiveSinkClause_eq_blockNeClause]
        rw [eval_blockNeClause_decodeOpt_eq_some]
        have hnotA : (rowPerm ρ last).symm j ∉ A := by
          intro hmemA
          apply hnotmem
          rw [Finset.mem_biUnion]
          exact ⟨(rowPerm ρ last).symm j, hmemA, by simpa using hj⟩
        have hnc : colActive x ((rowPerm ρ last).symm j) = false := by
          by_contra hne
          simp only [Bool.not_eq_false] at hne
          exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        have hsucc := randSoPLInput_gridSucc ρ x last j
        simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hsucc
        change gridSucc y (last, j) ≠ some k
        rw [hsucc]
        simp
      · push Not at hs
        exact eval_soplCNF_non_sink_of_only_active_sinks honly hs
    rw [map_mul, Clause.eval_toBoolPoly, hsat]
    simp
  unfold rIdeal
  dsimp only
  change |((Fintype.card (RowPerms n) : ℝ) * (A.card : ℝ))⁻¹ *
      (∑ ρ : RowPerms n, ∑ c ∈ A,
        MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
          (sinkPoly poly (rowPerm ρ last c))) -
    (A.card : ℝ)⁻¹| ≤ ε * (A.card : ℝ)⁻¹
  simp_rw [hinner]
  have hGne : (Fintype.card (RowPerms n) : ℝ) ≠ 0 := ne_of_gt hGpos
  have hAne : (A.card : ℝ) ≠ 0 := ne_of_gt hApos
  have hdiff :
      ((Fintype.card (RowPerms n) : ℝ) * (A.card : ℝ))⁻¹ *
        (∑ ρ : RowPerms n, ∑ idx : Fin (soplCNF n).length,
          MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
            (poly idx * ((soplCNF n).get idx).toBoolPoly ℝ)) -
      (A.card : ℝ)⁻¹ =
      ((Fintype.card (RowPerms n) : ℝ) * (A.card : ℝ))⁻¹ *
        ∑ ρ : RowPerms n,
          ((∑ idx : Fin (soplCNF n).length,
            MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
              (poly idx * ((soplCNF n).get idx).toBoolPoly ℝ)) - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      mul_sub]
    congr 1
    field_simp
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hGpos hApos))]
  calc ((Fintype.card (RowPerms n) : ℝ) * (A.card : ℝ))⁻¹ *
          |∑ ρ : RowPerms n, ((∑ idx : Fin (soplCNF n).length,
            MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
              (poly idx * ((soplCNF n).get idx).toBoolPoly ℝ)) - 1)|
      ≤ ((Fintype.card (RowPerms n) : ℝ) * (A.card : ℝ))⁻¹ *
          ∑ ρ : RowPerms n, |(∑ idx : Fin (soplCNF n).length,
            MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
              (poly idx * ((soplCNF n).get idx).toBoolPoly ℝ)) - 1| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ((Fintype.card (RowPerms n) : ℝ) * (A.card : ℝ))⁻¹ *
          ∑ _ρ : RowPerms n, ε := by
        gcongr
        exact happrox _
    _ = ε * (A.card : ℝ)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

/-- Degree of `rPoly poly` is at most `k` when `poly` has degree `≤ k`. -/
public theorem rPoly_mem_lowDegree {n k : ℕ} [NeZero n]
    (poly : Fin (soplCNF n).length → MvPolynomial (GridVar n) ℝ)
    (hk : ∀ idx : Fin (soplCNF n).length,
      poly idx ≠ 0 → (poly idx).totalDegree + ((soplCNF n).get idx).length ≤ k) :
    rPoly poly ∈ lowDegree ℝ (Fin (n - 1)) k := by
  unfold rPoly
  dsimp only
  let last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one⟩
  let z : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  change (fun x : BitString (n - 1) =>
      ((Fintype.card (RowPerms n) : ℝ))⁻¹ *
        ∑ ρ : RowPerms n,
          MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
            (sinkPoly poly (rowPerm ρ last z))) ∈
    lowDegree ℝ (Fin (n - 1)) k
  have hsum :
      (fun x : BitString (n - 1) =>
        ∑ ρ : RowPerms n,
          MvPolynomial.eval (bitPoint (randSoPLInput n ρ x)) (sinkPoly poly (rowPerm ρ last z))) ∈
      lowDegree ℝ (Fin (n - 1)) k := by
    have hfn :
        (fun x : BitString (n - 1) =>
          ∑ ρ : RowPerms n,
            MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
              (sinkPoly poly (rowPerm ρ last z))) =
        ∑ ρ : RowPerms n, fun x : BitString (n - 1) =>
          MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
            (sinkPoly poly (rowPerm ρ last z)) := by
      funext x; rw [Finset.sum_apply]
    rw [hfn]
    refine sum_mem_lowDegree Finset.univ fun ρ _ => ?_
    refine eval_randSoPLInput_mem_lowDegree ρ ?_
    unfold sinkPoly
    refine le_trans (totalDegree_sum_le _ _) ?_
    rw [Finset.sup_le_iff]
    intro idx _
    by_cases h0 : poly idx = 0
    · simp [h0]
    · have h1 := MvPolynomial.totalDegree_mul (poly idx) (((soplCNF n).get idx).toBoolPoly ℝ)
      have h2 := Clause.totalDegree_toBoolPoly_le (R := ℝ) ((soplCNF n).get idx)
      have h3 := hk idx h0
      omega
  have hmul := mul_mem_lowDegree (const_mem_lowDegree 0 ((Fintype.card (RowPerms n) : ℝ)⁻¹)) hsum
  rw [zero_add] at hmul
  exact hmul

private theorem card_colActive_eq {n : ℕ} [NeZero n] (x : BitString (n - 1)) :
    (Finset.univ.filter fun c : Fin n => colActive x c = true).card = 1 + weight x := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let z : Fin n := ⟨0, hn⟩
  have hz : z ∈ Finset.univ.filter fun c : Fin n => colActive x c = true :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [colActive, z]⟩
  rw [← Finset.card_erase_add_one hz, Nat.add_comm]
  congr 1
  refine Finset.card_bij (fun c hc => (⟨c.val - 1, by
      have hlt := c.isLt
      have hne : c ≠ z := (Finset.mem_erase.mp hc).1
      have hc0 : c.val ≠ 0 := fun h => hne (Fin.ext h)
      omega⟩ : Fin (n - 1))) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_erase, Finset.mem_filter] at hc
    have hc0 : 0 < c.val := by
      have : c.val ≠ 0 := fun h => hc.1 (Fin.ext h)
      omega
    have hact := hc.2.2
    simp only [colActive, hc0, ↓reduceDIte] at hact
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hact⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    rw [Finset.mem_erase] at hc₁ hc₂
    have h1 : c₁.val ≠ 0 := fun h => hc₁.1 (Fin.ext h)
    have h2 : c₂.val ≠ 0 := fun h => hc₂.1 (Fin.ext h)
    have hv := congrArg Fin.val heq
    dsimp at hv
    exact Fin.ext (by omega)
  · intro i hi
    rw [Finset.mem_filter] at hi
    let c : Fin n := ⟨i.val + 1, by omega⟩
    refine ⟨c, ?_, Fin.ext (by simp [c])⟩
    refine Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [c, z] at this, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [colActive, c, hi.2]

/-- Core `0.01`-NS lower bound on `randSoPLInput` instances. -/
public theorem lemma_apx_ns_sopl_small_eps_on_rand {n k : ℕ} [NeZero n]
    (poly : Fin (soplCNF n).length → MvPolynomial (GridVar n) ℝ)
    (hk : ∀ idx : Fin (soplCNF n).length,
      poly idx ≠ 0 → (poly idx).totalDegree + ((soplCNF n).get idx).length ≤ k)
    (happrox : ∀ (ρ : RowPerms n) (x : BitString (n - 1)),
      |(∑ idx : Fin (soplCNF n).length,
          MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
            (poly idx * ((soplCNF n).get idx).toBoolPoly ℝ)) - 1| ≤ 1 / 100) :
    n ≤ 24 * k ^ 2 + 2 * k + 4 := by
  by_cases hkn : 2 * k + 4 ≤ n
  · let t : BitString (n - 1) → ℝ := fun x => 1 - (rPoly poly x) ^ 2
    have ht_deg : t ∈ lowDegree ℝ (Fin (n - 1)) (2 * k) := by
      have hr : rPoly poly ∈ lowDegree ℝ (Fin (n - 1)) k := rPoly_mem_lowDegree poly hk
      have hr2 : (rPoly poly) ^ 2 ∈ lowDegree ℝ (Fin (n - 1)) (2 * k) := pow_mem_lowDegree hr 2
      exact one_sub_mem_lowDegree hr2
    have ht_approx : ∀ x : BitString (n - 1), |t x - bitVal ℝ (orBool (n - 1) x)| ≤ 1 / 3 := by
      intro x
      have heq := claim_locally_ideal_eq poly hk hkn x
      have hri := rIdeal_approx poly x (fun ρ => happrox ρ x)
      dsimp only at hri
      rw [card_colActive_eq x, ← heq] at hri
      dsimp only [t]
      by_cases hor : orBool (n - 1) x = true
      · have hw1 : 1 ≤ weight x := by
          unfold orBool threshold at hor
          exact of_decide_eq_true hor
        have hm2 : (2 : ℝ) ≤ ((1 + weight x : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ≤ 1 + weight x by omega)
        have hminv_pos : (0 : ℝ) < ((1 + weight x : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by linarith)
        have hminv_le : ((1 + weight x : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
        have hr_bounds := abs_le.mp hri
        have hr_hi : rPoly poly x ≤ 101 / 200 := by nlinarith
        have hr_lo : 0 ≤ rPoly poly x := by nlinarith
        have hr2_le : (rPoly poly x) ^ 2 ≤ (101 / 200) ^ 2 := by nlinarith
        have hr2_nn : 0 ≤ (rPoly poly x) ^ 2 := sq_nonneg _
        simp only [hor, bitVal, ↓reduceIte]
        rw [abs_le]
        constructor <;> linarith
      · simp only [Bool.not_eq_true] at hor
        have hw0 : weight x = 0 := by
          unfold orBool threshold at hor
          simp only [decide_eq_false_iff_not, not_le] at hor
          omega
        rw [hw0] at hri
        norm_num at hri
        have hr_bounds := abs_le.mp hri
        simp only [hor, bitVal, Bool.false_eq_true, ↓reduceIte, sub_zero]
        rw [abs_le]
        constructor <;> nlinarith
    have hns := fact_or_approx_degree ht_deg ht_approx
    have : n - 1 ≤ 24 * k ^ 2 := by
      calc n - 1 ≤ 6 * (2 * k) ^ 2 := hns
        _ = 24 * k ^ 2 := by ring
    omega
  · omega

/-- Generalized Lemma 1 on `randSoPLInput` instances (used directly in Section 5 SA lower bound). -/
public theorem lemma_apx_ns_sopl_on_rand {n d : ℕ} [NeZero n]
    (poly : Fin (soplCNF n).length → MvPolynomial (GridVar n) ℝ)
    (hd : ∀ idx : Fin (soplCNF n).length,
      poly idx ≠ 0 → (poly idx).totalDegree + ((soplCNF n).get idx).length ≤ d)
    (happrox : ∀ (ρ : RowPerms n) (x : BitString (n - 1)),
      |(∑ idx : Fin (soplCNF n).length,
          MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
            (poly idx * ((soplCNF n).get idx).toBoolPoly ℝ)) - 1| ≤ 1 / 2) :
    n ≤ 1536 * d ^ 2 + 16 * d + 4 := by
  let p1 := epsNS_sq_poly (soplCNF n) poly
  let p2 := epsNS_sq_poly (soplCNF n) p1
  let p3 := epsNS_sq_poly (soplCNF n) p2
  have hd1 := epsNS_sq_poly_deg (soplCNF n) poly hd
  have hd2 := epsNS_sq_poly_deg (soplCNF n) p1 hd1
  have hd3 := epsNS_sq_poly_deg (soplCNF n) p2 hd2
  have hd3' : ∀ idx : Fin (soplCNF n).length,
      p3 idx ≠ 0 → (p3 idx).totalDegree + ((soplCNF n).get idx).length ≤ 8 * d := by
    intro idx hne
    have h := hd3 idx hne
    change (epsNS_sq_poly (soplCNF n) p2 idx).totalDegree + ((soplCNF n).get idx).length ≤ 8 * d
    omega
  have ha3 : ∀ (ρ : RowPerms n) (x : BitString (n - 1)),
      |(∑ idx : Fin (soplCNF n).length,
          MvPolynomial.eval (bitPoint (randSoPLInput n ρ x))
            (p3 idx * ((soplCNF n).get idx).toBoolPoly ℝ)) - 1| ≤ 1 / 100 := by
    intro ρ x
    have ha1 := epsNS_sq_poly_approx (soplCNF n) poly (randSoPLInput n ρ x) (happrox ρ x)
    have ha2 := epsNS_sq_poly_approx (soplCNF n) p1 (randSoPLInput n ρ x) ha1
    have ha3' := epsNS_sq_poly_approx (soplCNF n) p2 (randSoPLInput n ρ x) ha2
    exact le_trans ha3' (by norm_num)
  have h := lemma_apx_ns_sopl_small_eps_on_rand p3 hd3' ha3
  calc n ≤ 24 * (8 * d) ^ 2 + 2 * (8 * d) + 4 := h
    _ = 1536 * d ^ 2 + 16 * d + 4 := by ring

/-- Lemma 1 (`lem:apx-ns`, `main.tex:695-697`): every `(1/2)`-approximate Nullstellensatz
refutation of `soplCNF n` of degree `d` satisfies `n ≤ 1536 * d ^ 2 + 16 * d + 4`
(i.e. `d = Ω(√n)`). -/
public theorem lemma_apx_ns_sopl {n d : ℕ} [NeZero n]
    (π : EpsNSRefutation (soplCNF n) (1 / 2)) (hd : π.HasDegree d) :
    n ≤ 1536 * d ^ 2 + 16 * d + 4 :=
  lemma_apx_ns_sopl_on_rand π.poly hd (fun ρ x => π.approx (randSoPLInput n ρ x))

end

end Papers.arxiv_2205_02168
