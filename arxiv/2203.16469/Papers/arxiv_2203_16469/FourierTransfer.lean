module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "Factorials and Legendre's
   three-square theorem: II", arXiv:2203.16469, https://arxiv.org/abs/2203.16469. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2203_16469.ThreeSquaresAutomaton

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Fourier Transfer Matrices and Period-24 Dyadic Recurrences

This module develops the Fourier block diagonalization of the 32-state binary transition operator
for $\Theta(n)$ into eight $4 \times 4$ integer matrices $A_\chi$ ($\chi \in \mathrm{Bool}^3$),
providing exact linear-representation formulas and period-$24$ dyadic error recurrences for
$\bar{S}_{(x,y,z)}(2^k)$ and $\bar{S}_{(x,y,z)}(3 \cdot 2^k)$ across all eight parity triples,
supporting Sections 4 and 5 of Rob Burns, *Factorials and Legendre's three-square theorem: II*
(`arXiv:2203.16469`).

## Main declarations

- `Papers.arxiv_2203_16469.sbarTripleCount0`,
  `Papers.arxiv_2203_16469.sbarTripleCount_add_zero_eq_sbarTripleCount0_add_end`,
  `Papers.arxiv_2203_16469.Theta_two_pow`,
  `Papers.arxiv_2203_16469.Theta_three_mul_two_pow`,
  `Papers.arxiv_2203_16469.sbarCount_two_pow_eq_count0`,
  `Papers.arxiv_2203_16469.sbarCount_three_mul_two_pow_eq_count0_add_one`:
  half-open $[0, n)$ fiber counts and exact endpoint values at $2^k$ and $3 \cdot 2^k$.
- `Papers.arxiv_2203_16469.chiSign`, `Papers.arxiv_2203_16469.tripleToBool`,
  `Papers.arxiv_2203_16469.fourierMat`, `Papers.arxiv_2203_16469.fourierInit`,
  `Papers.arxiv_2203_16469.fourierOut1`, `Papers.arxiv_2203_16469.fourierOut3`,
  `Papers.arxiv_2203_16469.fourierVecStep`, `Papers.arxiv_2203_16469.fourierVecIter`,
  `Papers.arxiv_2203_16469.fourierDot1`, `Papers.arxiv_2203_16469.fourierDot3`:
  the eight $4 \times 4$ Fourier transfer matrices and fast computable 4-tuple iteration.
- `Papers.arxiv_2203_16469.eight_mul_sbarTripleCount0_two_pow`,
  `Papers.arxiv_2203_16469.eight_mul_sbarTripleCount0_three_mul_two_pow`,
  `Papers.arxiv_2203_16469.sbarTripleCount0TwoPowEval`,
  `Papers.arxiv_2203_16469.sbarTripleCount0ThreeTwoPowEval`,
  `Papers.arxiv_2203_16469.sbarTripleCount0_two_pow_add_24`,
  `Papers.arxiv_2203_16469.sbarTripleCount0_three_mul_two_pow_add_24`:
  exact Fourier formulas, fast evaluators, and period-$24$ dyadic error recurrences for all
  triples $(x, y, z) \in (\mathbb{Z}/2\mathbb{Z})^3$ and all $k \ge 2$.

## Source correspondence

- `factorial-Part2.tex`:
  - , , , :
    linear-representation counting identities and period-$24$ dyadic recurrences.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_16469

/-! ### Half-open $[0, n)$ fiber counts and exact values at $2^k$ and $3 \cdot 2^k$ -/

section EndpointCounts

/-- Fiber counting function on $[0, n)$:
$\bar{S}^0_{(x,y,z)}(n) = \#\{0 \le r < n \mid \Theta(r) = (x, y, z)\}$. -/
def sbarTripleCount0 (t : ZMod 2 × ZMod 2 × ZMod 2) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun r ↦ Theta r = t)).card

/-- Defining formula for `sbarTripleCount0`. -/
theorem sbarTripleCount0_def (t : ZMod 2 × ZMod 2 × ZMod 2) (n : ℕ) :
    sbarTripleCount0 t n = ((Finset.range n).filter (fun r ↦ Theta r = t)).card := by
  rfl

/-- Exact endpoint relation between `sbarTripleCount` on `[1, n]` and `sbarTripleCount0` on
`[0, n)` for `n ≥ 1`. -/
theorem sbarTripleCount_add_zero_eq_sbarTripleCount0_add_end (t : ZMod 2 × ZMod 2 × ZMod 2)
    {n : ℕ} (hn : 1 ≤ n) :
    sbarTripleCount t n + (if Theta 0 = t then 1 else 0) =
      sbarTripleCount0 t n + (if Theta n = t then 1 else 0) := by
  rw [sbarTripleCount_def, sbarTripleCount0_def]
  have h1 : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h2 : Finset.Icc 0 n = insert n (Finset.range n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_range]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  have hnnot : n ∉ Finset.range n := by simp
  have hc1 : ((Finset.Icc 0 n).filter (fun r ↦ Theta r = t)).card =
      ((Finset.Icc 1 n).filter (fun r ↦ Theta r = t)).card + if Theta 0 = t then 1 else 0 := by
    rw [h1, Finset.filter_insert]
    split_ifs with h0
    · rw [Finset.card_insert_of_notMem (by simp [h0not])]
    · rfl
  have hc2 : ((Finset.Icc 0 n).filter (fun r ↦ Theta r = t)).card =
      ((Finset.range n).filter (fun r ↦ Theta r = t)).card + if Theta n = t then 1 else 0 := by
    rw [h2, Finset.filter_insert]
    split_ifs with h0
    · rw [Finset.card_insert_of_notMem (by simp [hnnot])]
    · rfl
  omega

private lemma eval_replicate_zero_geTwo (j : ℕ) :
    thetaDFAO.eval (List.replicate (j + 2) (0 : Fin 2)) =
      .geTwo false false false false false := by
  induction j with
  | zero =>
      change thetaDFAO.eval ([0, 0] : List (Fin 2)) = _
      rw [thetaDFAO.eval_cons, thetaDFAO_start, thetaDFAO_step, thetaStep_empty,
        TauCeti.DFAO.evalFrom_singleton, thetaDFAO_step, thetaStep_one]
      rfl
  | succ j ih =>
      rw [show j + 1 + 2 = (j + 2) + 1 by omega, List.replicate_succ',
        thetaDFAO.eval_append_singleton, thetaDFAO_step, ih, thetaStep_geTwo]
      rfl

private lemma ofDigits_replicate_zero (k : ℕ) :
    Nat.ofDigits 2 ((List.replicate k (0 : Fin 2)).map Fin.val) = 0 := by
  induction k with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, Nat.ofDigits_cons]

/-- Exact value $\Theta(2^k) = (1, 1, 0)$ for all $k \ge 2$. -/
theorem Theta_two_pow {k : ℕ} (hk : 2 ≤ k) : Theta (2 ^ k) = (1, 1, 0) := by
  have hw : Nat.ofDigits 2 ((List.replicate k (0 : Fin 2) ++ [1]).map Fin.val) = 2 ^ k := by
    rw [List.map_append, Nat.ofDigits_append, ofDigits_replicate_zero]
    simp
  rw [← hw, ← thetaDFAO_output_eval]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [thetaDFAO.eval_append_singleton, thetaDFAO_step, eval_replicate_zero_geTwo m,
    thetaStep_geTwo, thetaDFAO_output, thetaOutput_geTwo]
  simp only [boolToZMod2_def]
  decide

/-- Exact value $\Theta(3 \cdot 2^k) = (0, 0, 1)$ for all $k \ge 2$. -/
theorem Theta_three_mul_two_pow {k : ℕ} (hk : 2 ≤ k) : Theta (3 * 2 ^ k) = (0, 0, 1) := by
  have hw : Nat.ofDigits 2 ((List.replicate k (0 : Fin 2) ++ [1, 1]).map Fin.val) = 3 * 2 ^ k := by
    rw [List.map_append, Nat.ofDigits_append, ofDigits_replicate_zero]
    simp only [List.length_map, List.length_replicate, zero_add, List.map_cons,
      List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, Fin.val_one, mul_zero, add_zero]
    ring
  rw [← hw, ← thetaDFAO_output_eval]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [show List.replicate (m + 2) (0 : Fin 2) ++ [1, 1] =
      (List.replicate (m + 2) (0 : Fin 2) ++ [1]) ++ [1] by simp,
    thetaDFAO.eval_append_singleton, thetaDFAO.eval_append_singleton,
    thetaDFAO_step, thetaDFAO_step, eval_replicate_zero_geTwo m,
    thetaStep_geTwo, thetaStep_geTwo, thetaDFAO_output, thetaOutput_geTwo]
  simp only [boolToZMod2_def]
  decide

/-- For $k \ge 2$, $\bar{S}(2^k)$ equals the $[0, 2^k)$ count $\bar{S}^0_{(0,0,1)}(2^k)$. -/
theorem sbarCount_two_pow_eq_count0 {k : ℕ} (hk : 2 ≤ k) :
    sbarCount (2 ^ k) = sbarTripleCount0 (0, 0, 1) (2 ^ k) := by
  rw [sbarCount_eq_sbarTripleCount]
  have h := sbarTripleCount_add_zero_eq_sbarTripleCount0_add_end (0, 0, 1)
    (Nat.one_le_pow k 2 (by decide))
  rw [Theta_zero, Theta_two_pow hk] at h
  have h0 : ((0, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2) ≠ (0, 0, 1) := by decide
  have h1 : ((1, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2) ≠ (0, 0, 1) := by decide
  simp only [h0, h1, ↓reduceIte, add_zero] at h
  exact h

/-- For $k \ge 2$, $\bar{S}(3 \cdot 2^k) = \bar{S}^0_{(0,0,1)}(3 \cdot 2^k) + 1$. -/
theorem sbarCount_three_mul_two_pow_eq_count0_add_one {k : ℕ} (hk : 2 ≤ k) :
    sbarCount (3 * 2 ^ k) = sbarTripleCount0 (0, 0, 1) (3 * 2 ^ k) + 1 := by
  rw [sbarCount_eq_sbarTripleCount]
  have hpos : 1 ≤ 3 * 2 ^ k := by
    have := Nat.one_le_pow k 2 (by decide)
    omega
  have h := sbarTripleCount_add_zero_eq_sbarTripleCount0_add_end (0, 0, 1) hpos
  rw [Theta_zero, Theta_three_mul_two_pow hk] at h
  have h0 : ((0, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2) ≠ (0, 0, 1) := by decide
  simp only [h0, ↓reduceIte, add_zero] at h
  exact h

end EndpointCounts

/-! ### Fourier transfer matrices $A_\chi$ and fast 4-tuple iteration -/

section FourierBlocks

/-- Character sign $(-1)^{\langle \chi, t \rangle}$ on `Bool × Bool × Bool`. -/
def chiSign (χ t : Bool × Bool × Bool) : ℤ :=
  if xor (xor (χ.1 && t.1) (χ.2.1 && t.2.1)) (χ.2.2 && t.2.2) then -1 else 1

/-- Conversion of a parity triple in $(\mathbb{Z}/2\mathbb{Z})^3$ to `Bool × Bool × Bool`. -/
def tripleToBool (t : ZMod 2 × ZMod 2 × ZMod 2) : Bool × Bool × Bool :=
  (t.1 == 1, t.2.1 == 1, t.2.2 == 1)

private lemma boolToZMod2_tripleToBool (t : ZMod 2 × ZMod 2 × ZMod 2) :
    (boolToZMod2 (tripleToBool t).1, boolToZMod2 (tripleToBool t).2.1,
      boolToZMod2 (tripleToBool t).2.2) = t := by
  rcases t with ⟨x, y, z⟩
  simp only [boolToZMod2_def, tripleToBool]
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

private def xorTriple (a b : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2 b.2.2)

private lemma chiSign_xor (χ a b : Bool × Bool × Bool) :
    chiSign χ (xorTriple a b) = chiSign χ a * chiSign χ b := by
  rcases χ with ⟨u, v, w⟩
  rcases a with ⟨a1, a2, a3⟩
  rcases b with ⟨b1, b2, b3⟩
  cases u <;> cases v <;> cases w <;>
    cases a1 <;> cases a2 <;> cases a3 <;>
    cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma sum_chiSign_mul (t₁ t₂ : Bool × Bool × Bool) :
    ∑ χ : Bool × Bool × Bool, chiSign χ t₁ * chiSign χ t₂ = if t₁ = t₂ then 8 else 0 := by
  rcases t₁ with ⟨a1, a2, a3⟩
  rcases t₂ with ⟨b1, b2, b3⟩
  cases a1 <;> cases a2 <;> cases a3 <;>
    cases b1 <;> cases b2 <;> cases b3 <;> decide

private def stepDelta (p : Fin 4) (b : Fin 2) : Bool × Bool × Bool :=
  let p2 := p.val / 2
  let p1 := p.val % 2
  let win := p2 + 2 * p1 + 4 * b.val
  (b.val == 1, win == 3 || win == 4, win == 5 || win == 6)

private def nextPair (p : Fin 4) (b : Fin 2) : Fin 4 :=
  ⟨2 * (p.val % 2) + b.val, by omega⟩

private def outOffset (h : Fin 3) (p : Fin 4) : Bool × Bool × Bool :=
  let p2 := (p.val / 2) == 1
  let p1 := (p.val % 2) == 1
  match h.val with
  | 0 => (false, p2 && p1, false)
  | 1 =>
      let w1 := p2.toNat + 2 * p1.toNat + 4
      (true, xor (w1 == 3 || w1 == 4) p1, w1 == 5 || w1 == 6)
  | _ =>
      let w1 := p2.toNat + 2 * p1.toNat
      let w2 := p1.toNat + 4
      (true, xor (w1 == 3 || w1 == 4) (w2 == 3 || w2 == 4),
        xor (w1 == 5 || w1 == 6) (w2 == 5 || w2 == 6))

/-- The $4 \times 4$ integer Fourier transfer matrix $A_\chi$ for character
$\chi \in \mathrm{Bool}^3$. -/
def fourierMat (χ : Bool × Bool × Bool) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    (if nextPair i 0 = j then chiSign χ (stepDelta i 0) else 0) +
      if nextPair i 1 = j then chiSign χ (stepDelta i 1) else 0

/-- Initial Fourier row vector after $k = 2$ LSD bits. -/
def fourierInit (χ : Bool × Bool × Bool) : Fin 4 → ℤ :=
  fun p ↦ if p.val % 2 = 0 then 1 else if χ.1 then -1 else 1

/-- Output weight vector for $[0, 2^k)$. -/
def fourierOut1 (χ : Bool × Bool × Bool) : Fin 4 → ℤ :=
  fun p ↦ chiSign χ (outOffset 0 p)

/-- Output weight vector for $[0, 3 \cdot 2^k)$. -/
def fourierOut3 (χ : Bool × Bool × Bool) : Fin 4 → ℤ :=
  fun p ↦ chiSign χ (outOffset 0 p) + chiSign χ (outOffset 1 p) + chiSign χ (outOffset 2 p)

/-- Fast 4-tuple step corresponding to right-multiplication by `fourierMat χ`. -/
def fourierVecStep (χ : Bool × Bool × Bool) (v : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let (v0, v1, v2, v3) := v
  (v0 * chiSign χ (stepDelta 0 0) + v2 * chiSign χ (stepDelta 2 0),
   v0 * chiSign χ (stepDelta 0 1) + v2 * chiSign χ (stepDelta 2 1),
   v1 * chiSign χ (stepDelta 1 0) + v3 * chiSign χ (stepDelta 3 0),
   v1 * chiSign χ (stepDelta 1 1) + v3 * chiSign χ (stepDelta 3 1))

/-- Initial 4-tuple for `fourierInit χ`. -/
def fourierInitTuple (χ : Bool × Bool × Bool) : ℤ × ℤ × ℤ × ℤ :=
  let s : ℤ := if χ.1 then -1 else 1
  (1, s, 1, s)

/-- $m$-fold iteration of `fourierVecStep` starting from `fourierInitTuple χ`. -/
def fourierVecIter (χ : Bool × Bool × Bool) : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => fourierInitTuple χ
  | m + 1 => fourierVecStep χ (fourierVecIter χ m)

/-- Read a `Fin 4 → ℤ` vector out of a 4-tuple. -/
def tupleToFin4 (v : ℤ × ℤ × ℤ × ℤ) : Fin 4 → ℤ
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | 3 => v.2.2.2

/-- Fast dot product of a 4-tuple with `fourierOut1 χ`. -/
def fourierDot1 (χ : Bool × Bool × Bool) (m : ℕ) : ℤ :=
  let v := fourierVecIter χ m
  v.1 * fourierOut1 χ 0 + v.2.1 * fourierOut1 χ 1 +
    v.2.2.1 * fourierOut1 χ 2 + v.2.2.2 * fourierOut1 χ 3

/-- Fast dot product of a 4-tuple with `fourierOut3 χ`. -/
def fourierDot3 (χ : Bool × Bool × Bool) (m : ℕ) : ℤ :=
  let v := fourierVecIter χ m
  v.1 * fourierOut3 χ 0 + v.2.1 * fourierOut3 χ 1 +
    v.2.2.1 * fourierOut3 χ 2 + v.2.2.2 * fourierOut3 χ 3

private lemma vecMul_fourierMat_tupleToFin4 (χ : Bool × Bool × Bool) (v : ℤ × ℤ × ℤ × ℤ) :
    Matrix.vecMul (tupleToFin4 v) (fourierMat χ) = tupleToFin4 (fourierVecStep χ v) := by
  ext j
  rcases v with ⟨v0, v1, v2, v3⟩
  fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, tupleToFin4, fourierMat,
      fourierVecStep, nextPair]

/-- `Matrix.vecMul (fourierInit χ) (fourierMat χ ^ m)` agrees with `fourierVecIter χ m`. -/
theorem vecMul_fourierMat_pow_eq_iter (χ : Bool × Bool × Bool) (m : ℕ) :
    Matrix.vecMul (fourierInit χ) (fourierMat χ ^ m) = tupleToFin4 (fourierVecIter χ m) := by
  induction m with
  | zero =>
      ext j
      fin_cases j <;> rcases χ with ⟨u, v, w⟩ <;> cases u <;>
        simp [fourierInit, fourierVecIter, fourierInitTuple, tupleToFin4]
  | succ m ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul, ih, vecMul_fourierMat_tupleToFin4]
      rfl

/-- Fast evaluation of the `[0, 2^k)` Fourier dot product via `fourierDot1`. -/
theorem dotProduct_fourierOut1_eq (χ : Bool × Bool × Bool) (m : ℕ) :
    dotProduct (Matrix.vecMul (fourierInit χ) (fourierMat χ ^ m)) (fourierOut1 χ) =
      fourierDot1 χ m := by
  rw [vecMul_fourierMat_pow_eq_iter, dotProduct, Fin.sum_univ_four]
  rfl

/-- Fast evaluation of the `[0, 3 * 2^k)` Fourier dot product via `fourierDot3`. -/
theorem dotProduct_fourierOut3_eq (χ : Bool × Bool × Bool) (m : ℕ) :
    dotProduct (Matrix.vecMul (fourierInit χ) (fourierMat χ ^ m)) (fourierOut3 χ) =
      fourierDot3 χ m := by
  rw [vecMul_fourierMat_pow_eq_iter, dotProduct, Fin.sum_univ_four]
  rfl

private def paddedBits (k n : ℕ) : List (Fin 2) :=
  List.ofFn fun i : Fin k ↦ Fin.ofNat 2 (n / 2 ^ i.val)

private lemma length_paddedBits (k n : ℕ) : (paddedBits k n).length = k := by
  simp [paddedBits]

private lemma paddedBits_succ (k n : ℕ) :
    paddedBits (k + 1) n = paddedBits k n ++ [Fin.ofNat 2 (n / 2 ^ k)] := by
  simp only [paddedBits, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc, Fin.val_last]

private lemma paddedBits_mod (k n : ℕ) :
    paddedBits k (n % 2 ^ k) = paddedBits k n := by
  simp only [paddedBits]
  congr 1
  funext i
  ext
  simp only [Fin.val_ofNat]
  have hi : i.val < k := i.isLt
  have hpow : 2 ^ k = 2 ^ i.val * (2 * 2 ^ (k - i.val - 1)) := by
    have : k = i.val + 1 + (k - i.val - 1) := by omega
    conv_lhs => rw [this, pow_add, pow_add]
    ring
  have hdiv : n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := (Nat.div_add_mod n (2 ^ k)).symm
  have hmul : 2 ^ k * (n / 2 ^ k) = 2 ^ i.val * (2 * (2 ^ (k - i.val - 1) * (n / 2 ^ k))) := by
    rw [hpow]
    ring
  have h1 : n / 2 ^ i.val =
      2 * (2 ^ (k - i.val - 1) * (n / 2 ^ k)) + (n % 2 ^ k) / 2 ^ i.val := by
    conv_lhs => rw [hdiv, hmul]
    rw [Nat.mul_add_div (Nat.two_pow_pos i.val)]
  rw [h1]
  omega

private lemma ofDigits_append_singleton (w : List (Fin 2)) (b : Fin 2) :
    Nat.ofDigits 2 ((w ++ [b]).map Fin.val) =
      b.val * 2 ^ w.length + Nat.ofDigits 2 (w.map Fin.val) := by
  rw [List.map_append, Nat.ofDigits_append]
  simp only [List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero,
    List.length_map]
  ring

private lemma ofDigits_paddedBits {k n : ℕ} (hn : n < 2 ^ k) :
    Nat.ofDigits 2 ((paddedBits k n).map Fin.val) = n := by
  induction k generalizing n with
  | zero =>
      have : n = 0 := by omega
      subst this
      simp [paddedBits]
  | succ k ih =>
      rw [paddedBits_succ, ofDigits_append_singleton, length_paddedBits,
        ← paddedBits_mod k n, ih (Nat.mod_lt n (Nat.two_pow_pos k))]
      have hdiv_lt : n / 2 ^ k < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have hmod2 : (Fin.ofNat 2 (n / 2 ^ k)).val = n / 2 ^ k := Nat.mod_eq_of_lt hdiv_lt
      rw [hmod2, mul_comm]
      exact Nat.div_add_mod n (2 ^ k)

private def statePair : ThetaState → Fin 4
  | .geTwo p2 p1 _ _ _ => ⟨2 * p2.toNat + p1.toNat, by cases p2 <;> cases p1 <;> decide⟩
  | _ => 0

private def statePar : ThetaState → Bool × Bool × Bool
  | .geTwo _ _ g a3 a5 => (g, a3, a5)
  | _ => (false, false, false)

private lemma thetaStep_geTwo_pair (p2 p1 g a3 a5 : Bool) (b : Fin 2) :
    statePair (thetaStep (.geTwo p2 p1 g a3 a5) b) =
      nextPair (statePair (.geTwo p2 p1 g a3 a5)) b := by
  rw [thetaStep_geTwo]
  cases p2 <;> cases p1 <;> fin_cases b <;> dsimp [statePair, nextPair]

private lemma thetaStep_geTwo_par (p2 p1 g a3 a5 : Bool) (b : Fin 2) :
    statePar (thetaStep (.geTwo p2 p1 g a3 a5) b) =
      xorTriple (g, a3, a5) (stepDelta (statePair (.geTwo p2 p1 g a3 a5)) b) := by
  rw [thetaStep_geTwo]
  cases p2 <;> cases p1 <;> cases g <;> cases a3 <;> cases a5 <;> fin_cases b <;> decide

private lemma thetaOutput_geTwo_offset (p2 p1 g a3 a5 : Bool) (h : Fin 3) :
    tripleToBool (thetaOutput (match h.val with
      | 0 => .geTwo p2 p1 g a3 a5
      | 1 => thetaStep (.geTwo p2 p1 g a3 a5) 1
      | _ => thetaStep (thetaStep (.geTwo p2 p1 g a3 a5) 0) 1)) =
      xorTriple (g, a3, a5) (outOffset h (statePair (.geTwo p2 p1 g a3 a5))) := by
  fin_cases h
  · simp only [thetaOutput_geTwo, tripleToBool, boolToZMod2_def]
    cases p2 <;> cases p1 <;> cases g <;> cases a3 <;> cases a5 <;> decide
  · simp only [Fin.val_one, thetaStep_geTwo, thetaOutput_geTwo, tripleToBool, boolToZMod2_def]
    cases p2 <;> cases p1 <;> cases g <;> cases a3 <;> cases a5 <;> decide
  · simp only [thetaStep_geTwo, thetaOutput_geTwo, tripleToBool, boolToZMod2_def]
    cases p2 <;> cases p1 <;> cases g <;> cases a3 <;> cases a5 <;> decide

private lemma eval_paddedBits_geTwo (m n : ℕ) :
    ∃ p2 p1 g a3 a5, thetaDFAO.eval (paddedBits (m + 2) n) = .geTwo p2 p1 g a3 a5 :=
  exists_thetaDFAO_eval_geTwo (by rw [length_paddedBits]; omega)

private lemma eval_paddedBits_two (n : ℕ) :
    thetaDFAO.eval (paddedBits 2 n) =
      thetaStep (thetaStep .empty (Fin.ofNat 2 n)) (Fin.ofNat 2 (n / 2)) := by
  have hlist : paddedBits 2 n = [Fin.ofNat 2 n, Fin.ofNat 2 (n / 2)] := by
    simp [paddedBits, List.ofFn_succ]
  rw [hlist, thetaDFAO.eval_cons, thetaDFAO_start, thetaDFAO_step,
    TauCeti.DFAO.evalFrom_singleton, thetaDFAO_step]

private lemma fourier_vec_eq_sum (χ : Bool × Bool × Bool) (m : ℕ) (j : Fin 4) :
    Matrix.vecMul (fourierInit χ) (fourierMat χ ^ m) j =
      ∑ n ∈ Finset.range (2 ^ (m + 2)),
        if statePair (thetaDFAO.eval (paddedBits (m + 2) n)) = j then
          chiSign χ (statePar (thetaDFAO.eval (paddedBits (m + 2) n)))
        else 0 := by
  induction m generalizing j with
  | zero =>
      simp only [pow_zero, Matrix.vecMul_one, zero_add]
      have h4 : (2 ^ 2 : ℕ) = 4 := by decide
      rw [h4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp only [eval_paddedBits_two, thetaStep_empty, thetaStep_one]
      fin_cases j <;> rcases χ with ⟨u, v, w⟩ <;> cases u <;> cases v <;> cases w <;> decide
  | succ m ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      have hvec :
          Matrix.vecMul (Matrix.vecMul (fourierInit χ) (fourierMat χ ^ m)) (fourierMat χ) j =
            ∑ i : Fin 4,
              Matrix.vecMul (fourierInit χ) (fourierMat χ ^ m) i * fourierMat χ i j := rfl
      rw [hvec]
      simp_rw [ih]
      have hsplit : ∑ n ∈ Finset.range (2 ^ (m + 1 + 2)),
          (if statePair (thetaDFAO.eval (paddedBits (m + 1 + 2) n)) = j then
            chiSign χ (statePar (thetaDFAO.eval (paddedBits (m + 1 + 2) n))) else 0) =
          (∑ n ∈ Finset.range (2 ^ (m + 2)),
            (if statePair (thetaDFAO.eval (paddedBits (m + 1 + 2) n)) = j then
              chiSign χ (statePar (thetaDFAO.eval (paddedBits (m + 1 + 2) n))) else 0)) +
          (∑ n ∈ Finset.range (2 ^ (m + 2)),
            (if statePair (thetaDFAO.eval (paddedBits (m + 1 + 2) (n + 2 ^ (m + 2)))) = j then
              chiSign χ (statePar (thetaDFAO.eval (paddedBits (m + 1 + 2) (n + 2 ^ (m + 2)))))
            else 0)) := by
        rw [show 2 ^ (m + 1 + 2) = 2 ^ (m + 2) + 2 ^ (m + 2) by ring, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [add_comm (2 ^ (m + 2)) n]
      rw [hsplit, ← Finset.sum_add_distrib]
      trans (∑ n ∈ Finset.range (2 ^ (m + 2)),
        ∑ i : Fin 4,
          (if statePair (thetaDFAO.eval (paddedBits (m + 2) n)) = i then
            chiSign χ (statePar (thetaDFAO.eval (paddedBits (m + 2) n))) else 0) *
            fourierMat χ i j)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn_lt : n < 2 ^ (m + 2) := Finset.mem_range.mp hn
        obtain ⟨p2, p1, g, a3, a5, hs⟩ := eval_paddedBits_geTwo m n
        have hsum_i :
            (∑ i : Fin 4,
              (if statePair (thetaDFAO.eval (paddedBits (m + 2) n)) = i then
                chiSign χ (statePar (thetaDFAO.eval (paddedBits (m + 2) n))) else 0) *
                fourierMat χ i j) =
            chiSign χ (g, a3, a5) * fourierMat χ (statePair (.geTwo p2 p1 g a3 a5)) j := by
          rw [hs]
          simp [statePar]
        rw [hsum_i, fourierMat, Matrix.of_apply, mul_add]
        have hstep0 : thetaDFAO.eval (paddedBits (m + 1 + 2) n) =
            thetaStep (.geTwo p2 p1 g a3 a5) 0 := by
          rw [show m + 1 + 2 = (m + 2) + 1 by omega, paddedBits_succ,
            thetaDFAO.eval_append_singleton, thetaDFAO_step, hs, Nat.div_eq_of_lt hn_lt]
          rfl
        have hstep1 : thetaDFAO.eval (paddedBits (m + 1 + 2) (n + 2 ^ (m + 2))) =
            thetaStep (.geTwo p2 p1 g a3 a5) 1 := by
          rw [show m + 1 + 2 = (m + 2) + 1 by omega, paddedBits_succ,
            show paddedBits (m + 2) (n + 2 ^ (m + 2)) = paddedBits (m + 2) n by
              rw [← paddedBits_mod (m + 2) (n + 2 ^ (m + 2)), Nat.add_mod_right,
                paddedBits_mod],
            thetaDFAO.eval_append_singleton, thetaDFAO_step, hs,
            show (n + 2 ^ (m + 2)) / 2 ^ (m + 2) = 1 by
              rw [Nat.add_div_right _ (Nat.two_pow_pos (m + 2)), Nat.div_eq_of_lt hn_lt]]
          rfl
        rw [hstep0, hstep1, thetaStep_geTwo_pair, thetaStep_geTwo_par,
          thetaStep_geTwo_pair, thetaStep_geTwo_par]
        simp only [chiSign_xor, mul_ite, mul_zero]

/-- Exact Fourier formula for `8 * sbarTripleCount0 t (2 ^ k)` when `2 ≤ k`. -/
theorem eight_mul_sbarTripleCount0_two_pow (t : ZMod 2 × ZMod 2 × ZMod 2) {k : ℕ} (hk : 2 ≤ k) :
    8 * (sbarTripleCount0 t (2 ^ k) : ℤ) =
      ∑ χ : Bool × Bool × Bool,
        chiSign χ (tripleToBool t) *
          dotProduct (Matrix.vecMul (fourierInit χ) (fourierMat χ ^ (k - 2))) (fourierOut1 χ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hrhs :
      (∑ χ : Bool × Bool × Bool,
        chiSign χ (tripleToBool t) *
          dotProduct (Matrix.vecMul (fourierInit χ) (fourierMat χ ^ m)) (fourierOut1 χ)) =
      ∑ n ∈ Finset.range (2 ^ (m + 2)),
        ∑ χ : Bool × Bool × Bool,
          chiSign χ (tripleToBool t) * chiSign χ (tripleToBool (Theta n)) := by
    have hdot : ∀ χ : Bool × Bool × Bool,
        dotProduct (Matrix.vecMul (fourierInit χ) (fourierMat χ ^ m)) (fourierOut1 χ) =
          ∑ n ∈ Finset.range (2 ^ (m + 2)), chiSign χ (tripleToBool (Theta n)) := by
      intro χ
      simp only [dotProduct, fourier_vec_eq_sum]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_lt : n < 2 ^ (m + 2) := Finset.mem_range.mp hn
      obtain ⟨p2, p1, g, a3, a5, hs⟩ := eval_paddedBits_geTwo m n
      rw [hs]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        statePar, fourierOut1, ← chiSign_xor]
      have hoff := thetaOutput_geTwo_offset p2 p1 g a3 a5 0
      dsimp only [Fin.val_zero] at hoff
      rw [← hoff]
      have hth : Theta n = thetaOutput (.geTwo p2 p1 g a3 a5) := by
        rw [← ofDigits_paddedBits hn_lt, ← thetaDFAO_output_eval, thetaDFAO_output, hs]
      rw [hth]
      rfl
    simp_rw [hdot, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hrhs, sbarTripleCount0_def, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sum_chiSign_mul]
  have hiff : tripleToBool t = tripleToBool (Theta n) ↔ Theta n = t := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have := congrArg (fun b : Bool × Bool × Bool ↦
      (boolToZMod2 b.1, boolToZMod2 b.2.1, boolToZMod2 b.2.2)) h
    simpa only [boolToZMod2_tripleToBool] using this.symm
  by_cases h : Theta n = t
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

/-- Exact Fourier formula for `8 * sbarTripleCount0 t (3 * 2 ^ k)` when `2 ≤ k`. -/
theorem eight_mul_sbarTripleCount0_three_mul_two_pow (t : ZMod 2 × ZMod 2 × ZMod 2) {k : ℕ}
    (hk : 2 ≤ k) :
    8 * (sbarTripleCount0 t (3 * 2 ^ k) : ℤ) =
      ∑ χ : Bool × Bool × Bool,
        chiSign χ (tripleToBool t) *
          dotProduct (Matrix.vecMul (fourierInit χ) (fourierMat χ ^ (k - 2))) (fourierOut3 χ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hrhs :
      (∑ χ : Bool × Bool × Bool,
        chiSign χ (tripleToBool t) *
          dotProduct (Matrix.vecMul (fourierInit χ) (fourierMat χ ^ m)) (fourierOut3 χ)) =
      ∑ h : Fin 3, ∑ n ∈ Finset.range (2 ^ (m + 2)),
        ∑ χ : Bool × Bool × Bool,
          chiSign χ (tripleToBool t) *
            chiSign χ (tripleToBool (Theta (h.val * 2 ^ (m + 2) + n))) := by
    have hdot : ∀ χ : Bool × Bool × Bool,
        dotProduct (Matrix.vecMul (fourierInit χ) (fourierMat χ ^ m)) (fourierOut3 χ) =
          ∑ h : Fin 3, ∑ n ∈ Finset.range (2 ^ (m + 2)),
            chiSign χ (tripleToBool (Theta (h.val * 2 ^ (m + 2) + n))) := by
      intro χ
      simp only [dotProduct, fourier_vec_eq_sum]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_lt : n < 2 ^ (m + 2) := Finset.mem_range.mp hn
      obtain ⟨p2, p1, g, a3, a5, hs⟩ := eval_paddedBits_geTwo m n
      rw [hs]
      simp only [fourierOut3, mul_add, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, statePar, Fin.sum_univ_three, ← chiSign_xor]
      have hoff0 := thetaOutput_geTwo_offset p2 p1 g a3 a5 0
      have hoff1 := thetaOutput_geTwo_offset p2 p1 g a3 a5 1
      have hoff2 := thetaOutput_geTwo_offset p2 p1 g a3 a5 2
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hoff0 hoff1 hoff2
      rw [← hoff0, ← hoff1, ← hoff2]
      have hth0 : Theta (0 * 2 ^ (m + 2) + n) = thetaOutput (.geTwo p2 p1 g a3 a5) := by
        rw [zero_mul, zero_add, ← ofDigits_paddedBits hn_lt, ← thetaDFAO_output_eval,
          thetaDFAO_output, hs]
      have hth1 : Theta (1 * 2 ^ (m + 2) + n) =
          thetaOutput (thetaStep (.geTwo p2 p1 g a3 a5) 1) := by
        have hw1 : Nat.ofDigits 2 ((paddedBits (m + 2) n ++ [1]).map Fin.val) =
            1 * 2 ^ (m + 2) + n := by
          rw [ofDigits_append_singleton, length_paddedBits, ofDigits_paddedBits hn_lt]
          simp
        rw [← hw1, ← thetaDFAO_output_eval, thetaDFAO_output,
          thetaDFAO.eval_append_singleton, thetaDFAO_step, hs]
      have hth2 : Theta (2 * 2 ^ (m + 2) + n) =
          thetaOutput (thetaStep (thetaStep (.geTwo p2 p1 g a3 a5) 0) 1) := by
        have hw2 : Nat.ofDigits 2 ((paddedBits (m + 2) n ++ [0, 1]).map Fin.val) =
            2 * 2 ^ (m + 2) + n := by
          rw [show paddedBits (m + 2) n ++ [0, 1] = (paddedBits (m + 2) n ++ [0]) ++ [1] by simp,
            ofDigits_append_singleton, ofDigits_append_singleton]
          simp only [List.length_append, List.length_singleton, length_paddedBits,
            ofDigits_paddedBits hn_lt, Fin.val_zero, Fin.val_one, zero_mul, zero_add, one_mul]
          ring
        rw [← hw2, ← thetaDFAO_output_eval, thetaDFAO_output,
          show paddedBits (m + 2) n ++ [0, 1] = (paddedBits (m + 2) n ++ [0]) ++ [1] by simp,
          thetaDFAO.eval_append_singleton, thetaDFAO.eval_append_singleton,
          thetaDFAO_step, thetaDFAO_step, hs]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hth0, hth1, hth2]
    simp_rw [hdot, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hrhs, sbarTripleCount0_def, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  have hpart : ∀ f : ℕ → ℤ, ∑ r ∈ Finset.range (3 * 2 ^ (m + 2)), f r =
      ∑ h : Fin 3, ∑ n ∈ Finset.range (2 ^ (m + 2)), f (h.val * 2 ^ (m + 2) + n) := by
    intro f
    rw [show 3 * 2 ^ (m + 2) = 2 ^ (m + 2) + 2 ^ (m + 2) + 2 ^ (m + 2) by ring,
      Finset.sum_range_add, Finset.sum_range_add, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, zero_add, one_mul,
      show ∀ n, 2 ^ (m + 2) + 2 ^ (m + 2) + n = 2 * 2 ^ (m + 2) + n by intro n; ring]
  rw [hpart]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sum_chiSign_mul]
  have hiff : tripleToBool t = tripleToBool (Theta (h.val * 2 ^ (m + 2) + n)) ↔
      Theta (h.val * 2 ^ (m + 2) + n) = t := by
    refine ⟨fun h' ↦ ?_, fun h' ↦ by rw [h']⟩
    have := congrArg (fun b : Bool × Bool × Bool ↦
      (boolToZMod2 b.1, boolToZMod2 b.2.1, boolToZMod2 b.2.2)) h'
    simpa only [boolToZMod2_tripleToBool] using this.symm
  by_cases heq : Theta (h.val * 2 ^ (m + 2) + n) = t
  · simp [heq, hiff.mpr heq]
  · simp [heq, mt hiff.mp heq]

/-- Fast exact evaluator for `8 * sbarTripleCount0 t (2 ^ k)` ($k \ge 2$). -/
def sbarTripleCount0TwoPowEval (t : Bool × Bool × Bool) (k : ℕ) : ℤ :=
  ∑ χ : Bool × Bool × Bool, chiSign χ t * fourierDot1 χ (k - 2)

/-- Fast exact evaluator for `8 * sbarTripleCount0 t (3 * 2 ^ k)` ($k \ge 2$). -/
def sbarTripleCount0ThreeTwoPowEval (t : Bool × Bool × Bool) (k : ℕ) : ℤ :=
  ∑ χ : Bool × Bool × Bool, chiSign χ t * fourierDot3 χ (k - 2)

/-- `8 * sbarTripleCount0 t (2 ^ k)` equals `sbarTripleCount0TwoPowEval (tripleToBool t) k`
for all $k \ge 2$. -/
theorem eight_mul_sbarTripleCount0_two_pow_eq_eval (t : ZMod 2 × ZMod 2 × ZMod 2) {k : ℕ}
    (hk : 2 ≤ k) :
    8 * (sbarTripleCount0 t (2 ^ k) : ℤ) = sbarTripleCount0TwoPowEval (tripleToBool t) k := by
  rw [eight_mul_sbarTripleCount0_two_pow t hk, sbarTripleCount0TwoPowEval]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [dotProduct_fourierOut1_eq]

/-- `8 * sbarTripleCount0 t (3 * 2 ^ k)` equals
`sbarTripleCount0ThreeTwoPowEval (tripleToBool t) k` for all $k \ge 2$. -/
theorem eight_mul_sbarTripleCount0_three_mul_two_pow_eq_eval (t : ZMod 2 × ZMod 2 × ZMod 2)
    {k : ℕ} (hk : 2 ≤ k) :
    8 * (sbarTripleCount0 t (3 * 2 ^ k) : ℤ) =
      sbarTripleCount0ThreeTwoPowEval (tripleToBool t) k := by
  rw [eight_mul_sbarTripleCount0_three_mul_two_pow t hk, sbarTripleCount0ThreeTwoPowEval]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [dotProduct_fourierOut3_eq]

private lemma fourier_trivial_vec (m : ℕ) :
    Matrix.vecMul (fourierInit (false, false, false)) (fourierMat (false, false, false) ^ m) =
      fun _ ↦ 2 ^ m := by
  induction m with
  | zero =>
      ext i
      fin_cases i <;> decide
  | succ m ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
      ext j
      fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, fourierMat,
        nextPair, chiSign, pow_succ] <;> ring

private lemma fourier_trivial_dot_out1 (m : ℕ) :
    dotProduct (Matrix.vecMul (fourierInit (false, false, false))
      (fourierMat (false, false, false) ^ m)) (fourierOut1 (false, false, false)) =
      2 ^ (m + 2) := by
  rw [fourier_trivial_vec]
  simp only [dotProduct, Fin.sum_univ_four, fourierOut1, chiSign]
  change 2 ^ m * 1 + 2 ^ m * 1 + 2 ^ m * 1 + 2 ^ m * 1 = 2 ^ (m + 2)
  ring

private lemma fourier_trivial_dot_out3 (m : ℕ) :
    dotProduct (Matrix.vecMul (fourierInit (false, false, false))
      (fourierMat (false, false, false) ^ m)) (fourierOut3 (false, false, false)) =
      3 * 2 ^ (m + 2) := by
  rw [fourier_trivial_vec]
  simp only [dotProduct, Fin.sum_univ_four, fourierOut3, chiSign]
  change 2 ^ m * (1 + 1 + 1) + 2 ^ m * (1 + 1 + 1) +
    2 ^ m * (1 + 1 + 1) + 2 ^ m * (1 + 1 + 1) = 3 * 2 ^ (m + 2)
  ring

private lemma fourierVecIter_26_eq {χ : Bool × Bool × Bool} (hχ : χ ≠ (false, false, false)) :
    let v2 := fourierVecIter χ 2
    fourierVecIter χ 26 = (4096 * v2.1, 4096 * v2.2.1, 4096 * v2.2.2.1, 4096 * v2.2.2.2) := by
  rcases χ with ⟨u, v, w⟩
  cases u <;> cases v <;> cases w
  · exact absurd rfl hχ
  all_goals decide

private lemma fourier_nontrivial_vec_pow24 {χ : Bool × Bool × Bool}
    (hχ : χ ≠ (false, false, false)) :
    Matrix.vecMul (fourierInit χ) (fourierMat χ ^ 26) =
      (4096 : ℤ) • Matrix.vecMul (fourierInit χ) (fourierMat χ ^ 2) := by
  rw [vecMul_fourierMat_pow_eq_iter, vecMul_fourierMat_pow_eq_iter, fourierVecIter_26_eq hχ]
  ext j
  fin_cases j <;> rfl

private lemma fourier_nontrivial_dot_out1_add_24 {χ : Bool × Bool × Bool}
    (hχ : χ ≠ (false, false, false)) (m : ℕ) :
    dotProduct (Matrix.vecMul (fourierInit χ) (fourierMat χ ^ (m + 24))) (fourierOut1 χ) =
      4096 * dotProduct (Matrix.vecMul (fourierInit χ) (fourierMat χ ^ m)) (fourierOut1 χ) := by
  match m with
  | 0 =>
      rw [dotProduct_fourierOut1_eq, dotProduct_fourierOut1_eq]
      rcases χ with ⟨u, v, w⟩
      cases u <;> cases v <;> cases w
      · exact absurd rfl hχ
      all_goals decide
  | 1 =>
      rw [dotProduct_fourierOut1_eq, dotProduct_fourierOut1_eq]
      rcases χ with ⟨u, v, w⟩
      cases u <;> cases v <;> cases w
      · exact absurd rfl hχ
      all_goals decide
  | r + 2 =>
      rw [show r + 2 + 24 = 26 + r by omega, pow_add, ← Matrix.vecMul_vecMul,
        fourier_nontrivial_vec_pow24 hχ, Matrix.smul_vecMul,
        show r + 2 = 2 + r by omega, pow_add, ← Matrix.vecMul_vecMul,
        smul_dotProduct, smul_eq_mul]

private lemma fourier_nontrivial_dot_out3_add_24 {χ : Bool × Bool × Bool}
    (hχ : χ ≠ (false, false, false)) (m : ℕ) :
    dotProduct (Matrix.vecMul (fourierInit χ) (fourierMat χ ^ (m + 24))) (fourierOut3 χ) =
      4096 * dotProduct (Matrix.vecMul (fourierInit χ) (fourierMat χ ^ m)) (fourierOut3 χ) := by
  match m with
  | 0 =>
      rw [dotProduct_fourierOut3_eq, dotProduct_fourierOut3_eq]
      rcases χ with ⟨u, v, w⟩
      cases u <;> cases v <;> cases w
      · exact absurd rfl hχ
      all_goals decide
  | 1 =>
      rw [dotProduct_fourierOut3_eq, dotProduct_fourierOut3_eq]
      rcases χ with ⟨u, v, w⟩
      cases u <;> cases v <;> cases w
      · exact absurd rfl hχ
      all_goals decide
  | r + 2 =>
      rw [show r + 2 + 24 = 26 + r by omega, pow_add, ← Matrix.vecMul_vecMul,
        fourier_nontrivial_vec_pow24 hχ, Matrix.smul_vecMul,
        show r + 2 = 2 + r by omega, pow_add, ← Matrix.vecMul_vecMul,
        smul_dotProduct, smul_eq_mul]

/-- Period-$24$ dyadic error recurrence on $[0, 2^k)$ for every parity fiber $(x, y, z)$ and
all $k \ge 2$. -/
theorem sbarTripleCount0_two_pow_add_24 (t : ZMod 2 × ZMod 2 × ZMod 2) {k : ℕ} (hk : 2 ≤ k) :
    8 * (sbarTripleCount0 t (2 ^ (k + 24)) : ℤ) - 2 ^ (k + 24) =
      4096 * (8 * (sbarTripleCount0 t (2 ^ k) : ℤ) - 2 ^ k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [eight_mul_sbarTripleCount0_two_pow t (by omega),
    eight_mul_sbarTripleCount0_two_pow t (by omega),
    show m + 2 + 24 - 2 = m + 24 by omega, Nat.add_sub_cancel]
  have hsplit : ∀ f : (Bool × Bool × Bool) → ℤ,
      ∑ χ : Bool × Bool × Bool, f χ =
        f (false, false, false) +
          ∑ χ ∈ Finset.univ.erase (false, false, false), f χ := fun f ↦
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ _)).symm
  rw [hsplit, hsplit]
  have hchi0 : chiSign (false, false, false) (tripleToBool t) = 1 := rfl
  rw [hchi0, one_mul, one_mul, fourier_trivial_dot_out1, fourier_trivial_dot_out1,
    show m + 24 + 2 = m + 2 + 24 by omega, add_sub_cancel_left, add_sub_cancel_left,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ hχ ↦ ?_
  have hne : χ ≠ (false, false, false) := (Finset.mem_erase.mp hχ).1
  rw [fourier_nontrivial_dot_out1_add_24 hne m]
  ring

/-- Period-$24$ dyadic error recurrence on $[0, 3 \cdot 2^k)$ for every parity fiber $(x, y, z)$
and all $k \ge 2$. -/
theorem sbarTripleCount0_three_mul_two_pow_add_24 (t : ZMod 2 × ZMod 2 × ZMod 2) {k : ℕ}
    (hk : 2 ≤ k) :
    8 * (sbarTripleCount0 t (3 * 2 ^ (k + 24)) : ℤ) - 3 * 2 ^ (k + 24) =
      4096 * (8 * (sbarTripleCount0 t (3 * 2 ^ k) : ℤ) - 3 * 2 ^ k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [eight_mul_sbarTripleCount0_three_mul_two_pow t (by omega),
    eight_mul_sbarTripleCount0_three_mul_two_pow t (by omega),
    show m + 2 + 24 - 2 = m + 24 by omega, Nat.add_sub_cancel]
  have hsplit : ∀ f : (Bool × Bool × Bool) → ℤ,
      ∑ χ : Bool × Bool × Bool, f χ =
        f (false, false, false) +
          ∑ χ ∈ Finset.univ.erase (false, false, false), f χ := fun f ↦
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ _)).symm
  rw [hsplit, hsplit]
  have hchi0 : chiSign (false, false, false) (tripleToBool t) = 1 := rfl
  rw [hchi0, one_mul, one_mul, fourier_trivial_dot_out3, fourier_trivial_dot_out3,
    show m + 24 + 2 = m + 2 + 24 by omega, add_sub_cancel_left, add_sub_cancel_left,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ hχ ↦ ?_
  have hne : χ ≠ (false, false, false) := (Finset.mem_erase.mp hχ).1
  rw [fourier_nontrivial_dot_out3_add_24 hne m]
  ring

end FourierBlocks

end Papers.arxiv_2203_16469
