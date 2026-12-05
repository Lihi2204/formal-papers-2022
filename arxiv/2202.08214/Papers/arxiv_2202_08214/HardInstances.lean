module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, "Lower Bounds for Subset Sum in
   Resolution with Modular Counting", arXiv:2202.08214, https://arxiv.org/abs/2202.08214.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08214.Defs
public import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import PaperLib.InformationTheory.Coding.GilbertVarshamov
import PaperLib.InformationTheory.Coding.SpherePacking
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hard Instances Based on Error-Correcting Codes

This module formalizes Section 4 (`hardInstSec`) of arXiv:2202.08214:

1. **Complexity of `LinSys^(p)`** (`gacr.tex:609-615`): defines `LinSysInstance`, its polynomial
   encoding `encLinSys`, the satisfiable language `LinSysSat p`, and its complement
   `LinSys p := (LinSysSat p)ᶜ`, and proves `linSys_coNPComplete` (`Cslib.Complexity.coNPComplete`)
   for every prime `p ≥ 5` (in fact every `p ≥ 4`) by a zero-slack polynomial-time reduction from
   `Cslib.Complexity.PositiveOneInExactThreeSAT`.
2. **Existence of `ECC^0_n` instances** (`gacr.tex:617-624`): using the linear Varshamov–Gilbert
   bound (`TauCeti.LinearCode.exists_linearCode_varshamov_gilbert`) and the $q$-ary entropy volume
   bound (`Coding.hammingBallVolume_le_rpow_qaryEntropyBase_of_le`), proves `exists_eccZero_family`:
   for every prime `p ≥ 5`, there exist `δ > 0` and `N₀` such that for all `n ≥ N₀`, there is an
   instance in `ECC_{n, k_n, d_n}` with `k_n = ⌈(log_2 p)⁻¹ * n⌉ + 1` and `d_n ≥ δ * n` (hence
   `d_n = Ω(n / log_2 n)`).
3. **Optimal code rate matrices** (`gacr.tex:646-660`): proves `exists_optimalCodeRate_eccInstance`,
   extracting from any linear code of rate strictly above `(log_2 p)⁻¹` and minimum distance `≥ d`
   a shortened subcode with `IsOptimalCodeRate` and `ECCInstance` structure.
4. **Conjecture implication** (`gacr.tex:665-671`): proves
   `simplerRobustnessConjecture_imp_robustnessConjecture`, showing that Conjecture
   `\ref{robuConjSimpler}` implies Conjecture `\ref{robuConj}`.
-/

public section

namespace Papers.arxiv_2202_08214

open Cslib.Complexity Cslib.Logic.PL Matrix Turing.MultiTapeTM ComputableInPolyTime

/-! ### `LinSys^(p)` and its `coNP`-completeness -/

/-- A finite linear system `(A, b)` over `ZMod p`: `numVars` Boolean variables and a list of rows
`(coeffs, rhs)`, where each row encodes the linear equation `∑ j, coeffs[j] * x_j = rhs (mod p)`.
Missing row entries default to `0`. -/
@[ext]
structure LinSysInstance where
  /-- Number of Boolean variables `n`. -/
  numVars : ℕ
  /-- Rows `(coeffs, rhs)` of the augmented matrix `[A | b]`. -/
  rows : List (List ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Polynomial-size encoding of a `LinSysInstance`: `numVars` in unary (bounded by the column
dimension of the matrix) paired with the framed list of rows with binary entries. -/
enc_structure encLinSys : LinSysInstance where
  numVars : encUnary, rows : (encList (encPair (encList encNat) encNat))

attribute [local fun_prop] encLinSys_numVars_polyTime encLinSys_rows_polyTime
  encLinSys_mk_polyTime

/-- The `k × n` coefficient matrix over `ZMod p` determined by a `LinSysInstance`. -/
def LinSysInstance.toMatrix (p : ℕ) (inst : LinSysInstance) :
    Matrix (Fin inst.rows.length) (Fin inst.numVars) (ZMod p) :=
  fun i j ↦ (((inst.rows.get i).1.getD j.1 0 : ℕ) : ZMod p)

/-- The right-hand side vector `b ∈ (ZMod p)^k` determined by a `LinSysInstance`. -/
def LinSysInstance.toRhs (p : ℕ) (inst : LinSysInstance) :
    Fin inst.rows.length → ZMod p :=
  fun i ↦ (((inst.rows.get i).2 : ℕ) : ZMod p)

@[simp]
theorem LinSysInstance.toMatrix_apply (p : ℕ) (inst : LinSysInstance)
    (i : Fin inst.rows.length) (j : Fin inst.numVars) :
    inst.toMatrix p i j = (((inst.rows.get i).1.getD j.1 0 : ℕ) : ZMod p) := by rfl

@[simp]
theorem LinSysInstance.toRhs_apply (p : ℕ) (inst : LinSysInstance)
    (i : Fin inst.rows.length) :
    inst.toRhs p i = (((inst.rows.get i).2 : ℕ) : ZMod p) := by rfl

/-- The set of 0-1 satisfiable linear systems over `ZMod p`. -/
def LinSysSat (p : ℕ) : Set LinSysInstance :=
  {inst | ∃ x : Fin inst.numVars → Bool, inst.toMatrix p *ᵥ boolVec p x = inst.toRhs p}

theorem mem_linSysSat_iff (p : ℕ) (inst : LinSysInstance) :
    inst ∈ LinSysSat p ↔
      ∃ x : Fin inst.numVars → Bool, inst.toMatrix p *ᵥ boolVec p x = inst.toRhs p :=
  Iff.rfl

/-- The language `LinSys^(p)` of 0-1 unsatisfiable linear systems over `ZMod p`
(Section 4, Definition at `gacr.tex:609-611`). -/
def LinSys (p : ℕ) : Set LinSysInstance :=
  (LinSysSat p)ᶜ

theorem mem_linSys_iff (p : ℕ) (inst : LinSysInstance) :
    inst ∈ LinSys p ↔
      ¬ ∃ x : Fin inst.numVars → Bool, inst.toMatrix p *ᵥ boolVec p x = inst.toRhs p :=
  Iff.rfl

/-- Integer inner product of a row's first `n` coefficients with a Boolean assignment list `w`. -/
private def linSysRowSum (n : ℕ) (w : List Bool) (coeffs : List ℕ) : ℕ :=
  (((coeffs.take n).zip w).map fun pr ↦ if pr.2 then pr.1 else 0).sum

private theorem linSysRowSum_cast_eq (p n : ℕ) (w : List Bool) (coeffs : List ℕ) :
    ((linSysRowSum n w coeffs : ℕ) : ZMod p) =
      ∑ j : Fin n, (((coeffs.getD j.1 0 : ℕ) : ZMod p) *
        boolVec p (fun j ↦ w.getD j.1 false) j) := by
  induction n generalizing w coeffs with
  | zero =>
    simp [linSysRowSum]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    cases coeffs with
    | nil =>
      simp [linSysRowSum]
    | cons c cs =>
      cases w with
      | nil =>
        simp [linSysRowSum, boolVec_apply]
      | cons b bs =>
        have hstep : linSysRowSum (n + 1) (b :: bs) (c :: cs) =
            (if b then c else 0) + linSysRowSum n bs cs := by
          simp [linSysRowSum]
        rw [hstep, Nat.cast_add, ih bs cs]
        congr 1
        · cases b <;> simp [boolVec_apply]

/-- Polynomial-time verifier for `LinSysSat p`: interprets the bit string certificate `w` as a
Boolean assignment `x_j = w[j]` (default `false`) and checks every equation modulo `p`. -/
def linSysVerifier (p : ℕ) (x : LinSysInstance × List Bool) : Bool :=
  x.1.rows.all fun row ↦ decide ((linSysRowSum x.1.numVars x.2 row.1) % p = row.2 % p)

private theorem linSysVerifier_eq_true_iff (p : ℕ) (inst : LinSysInstance) (w : List Bool) :
    linSysVerifier p (inst, w) = true ↔
      inst.toMatrix p *ᵥ boolVec p (fun j : Fin inst.numVars ↦ w.getD j.1 false) =
        inst.toRhs p := by
  simp only [linSysVerifier, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    funext i
    have hrow := h (inst.rows.get i) (List.get_mem _ _)
    have hcast : ((linSysRowSum inst.numVars w (inst.rows.get i).1 : ℕ) : ZMod p) =
        (((inst.rows.get i).2 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hrow
    rw [linSysRowSum_cast_eq] at hcast
    simpa [Matrix.mulVec, dotProduct] using hcast
  · intro h row hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
    have hi := congrFun h i
    have hcast : ((linSysRowSum inst.numVars w (inst.rows.get i).1 : ℕ) : ZMod p) =
        (((inst.rows.get i).2 : ℕ) : ZMod p) := by
      rw [linSysRowSum_cast_eq]
      simpa [Matrix.mulVec, dotProduct] using hi
    exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp hcast

private theorem computableInPolyTime_linSysVerifier (p : ℕ) :
    ComputableInPolyTime (linSysVerifier p) (encPair encLinSys encBits) encBool := by
  let encRow : List ℕ × ℕ ↪ List Bool := encPair (encList encNat) encNat
  let encArg : (LinSysInstance × List Bool) × (List ℕ × ℕ) ↪ List Bool :=
    encPair (encPair encLinSys encBits) encRow
  have hrows : ComputableInPolyTime (fun x : LinSysInstance × List Bool ↦ x.1.rows)
      (encPair encLinSys encBits) (encList encRow) :=
    encLinSys_rows_polyTime (fst encLinSys encBits)
  have hnumVars : ComputableInPolyTime
      (fun a : (LinSysInstance × List Bool) × (List ℕ × ℕ) ↦ a.1.1.numVars)
      encArg encUnary :=
    encLinSys_numVars_polyTime ((fst encLinSys encBits).comp (fst _ _))
  have hcoeffs : ComputableInPolyTime
      (fun a : (LinSysInstance × List Bool) × (List ℕ × ℕ) ↦ a.2.1)
      encArg (encList encNat) :=
    (fst (encList encNat) encNat).comp (snd _ _)
  have hrhs : ComputableInPolyTime
      (fun a : (LinSysInstance × List Bool) × (List ℕ × ℕ) ↦ a.2.2)
      encArg encNat :=
    (snd (encList encNat) encNat).comp (snd _ _)
  have htake : ComputableInPolyTime
      (fun a : (LinSysInstance × List Bool) × (List ℕ × ℕ) ↦ a.2.1.take a.1.1.numVars)
      encArg (encList encNat) :=
    listTakeWithInput hcoeffs hnumVars
  have hwList : ComputableInPolyTime
      (fun a : (LinSysInstance × List Bool) × (List ℕ × ℕ) ↦ a.1.2)
      encArg (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp ((snd encLinSys encBits).comp (fst _ _))
  have hzip : ComputableInPolyTime
      (fun a : (LinSysInstance × List Bool) × (List ℕ × ℕ) ↦
        (a.2.1.take a.1.1.numVars).zip a.1.2)
      encArg (encList (encPair encNat encBool)) :=
    (zip encNat encBool).comp (htake.prod hwList)
  have hsel : ComputableInPolyTime (fun pr : ℕ × Bool ↦ if pr.2 then pr.1 else 0)
      (encPair encNat encBool) encNat :=
    (snd encNat encBool).ite (fst encNat encBool) (const 0)
  have hsum : ComputableInPolyTime
      (fun a : (LinSysInstance × List Bool) × (List ℕ × ℕ) ↦
        linSysRowSum a.1.1.numVars a.1.2 a.2.1)
      encArg encNat := by
    unfold linSysRowSum
    exact binary_sum.comp ((map hsel).comp hzip)
  have hlhsMod : ComputableInPolyTime
      (fun a : (LinSysInstance × List Bool) × (List ℕ × ℕ) ↦
        linSysRowSum a.1.1.numVars a.1.2 a.2.1 % p)
      encArg encNat :=
    binary_mod.comp (hsum.prod (const p))
  have hrhsMod : ComputableInPolyTime
      (fun a : (LinSysInstance × List Bool) × (List ℕ × ℕ) ↦ a.2.2 % p)
      encArg encNat :=
    binary_mod.comp (hrhs.prod (const p))
  have hcheck : ComputableInPolyTime
      (fun a : (LinSysInstance × List Bool) × (List ℕ × ℕ) ↦
        decide (linSysRowSum a.1.1.numVars a.1.2 a.2.1 % p = a.2.2 % p))
      encArg encBool :=
    decide_eq' hlhsMod hrhsMod
  unfold linSysVerifier
  exact allWithInput (encA := encRow) hrows hcheck

/-- `LinSysSat p` belongs to `NP` for every modulus `p`. -/
theorem linSysSat_mem_NP (p : ℕ) : LinSysSat p ∈ NP encLinSys := by
  refine ⟨Polynomial.X, linSysVerifier p, computableInPolyTime_linSysVerifier p, ?_⟩
  refine IsVerifier.of_padding
    (fun inst w _ h ↦ (mem_linSysSat_iff p inst).mpr
      ⟨fun j ↦ w.getD j.1 false, (linSysVerifier_eq_true_iff p inst w).mp h⟩)
    fun inst hmem ↦ ?_
  obtain ⟨x, hx⟩ := (mem_linSysSat_iff p inst).mp hmem
  refine ⟨List.ofFn x, ?_, fun k ↦ ?_⟩
  · rw [List.length_ofFn, Polynomial.eval_X, encLinSys_apply]
    have hle := length_le_encPair_left encUnary
      (encList (encPair (encList encNat) encNat)) (inst.numVars, inst.rows)
    simpa [encUnary_apply] using hle
  · rw [linSysVerifier_eq_true_iff]
    have hx_eq :
        (fun j : Fin inst.numVars ↦
          (List.ofFn x ++ List.replicate k false).getD j.1 false) = x := by
      funext j
      have hj : j.1 < (List.ofFn x).length := by simp
      have hj' : j.1 < (List.ofFn x ++ List.replicate k false).length := by
        simp [List.length_append]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
        List.getElem_append_left hj, List.getElem_ofFn]
    rw [hx_eq]
    exact hx

/-- Zero-slack reduction from `PositiveOneInExactThreeSAT` to `LinSysSat p`: each positive
3-clause `{v₁, v₂, v₃}` with distinct variables becomes the linear equation `v₁ + v₂ + v₃ = 1`.
Invalid syntax instances are mapped to the trivially unsatisfiable equation `0 = 1`. -/
def positiveOneInExactThreeSATToLinSys (φ : CNF ℕ) : LinSysInstance :=
  if PositiveOneInExactThreeSAT.syntaxCheck φ then
    ⟨φ.distinctVars.length,
      φ.map fun c ↦
        (φ.distinctVars.map fun v ↦ if decide (v ∈ c.map Prod.fst) then 1 else 0, 1)⟩
  else
    ⟨0, [([], 1)]⟩

private theorem computableInPolyTime_positiveOneInExactThreeSATToLinSys :
    ComputableInPolyTime positiveOneInExactThreeSATToLinSys encCNF encLinSys := by
  let encRow : List ℕ × ℕ ↪ List Bool := encPair (encList encNat) encNat
  have hsyn : ComputableInPolyTime PositiveOneInExactThreeSAT.syntaxCheck encCNF encBool :=
    PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck
  have hdvars : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encCNF (encList encNat) :=
    CNF.computableInPolyTime_distinctVars encNat
  have hlen : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary :=
    (length_list encNat).comp hdvars
  -- Inner map over `φ.distinctVars` given `(φ, c)`.
  let encPhiC : CNF ℕ × Clause ℕ ↪ List Bool := encPair encCNF (encClause encNat)
  have hdvars_phiC : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ ↦ p.1.distinctVars)
      encPhiC (encList encNat) :=
    hdvars.comp (fst encCNF (encClause encNat))
  have hcvars : ComputableInPolyTime
      (fun p : (CNF ℕ × Clause ℕ) × ℕ ↦ p.1.2.map Prod.fst)
      (encPair encPhiC encNat) (encList encNat) :=
    (map (fst encNat encBool)).comp ((snd encCNF (encClause encNat)).comp (fst encPhiC encNat))
  have hmem : ComputableInPolyTime
      (fun p : (CNF ℕ × Clause ℕ) × ℕ ↦ decide (p.2 ∈ p.1.2.map Prod.fst))
      (encPair encPhiC encNat) encBool :=
    decide_mem hcvars (snd encPhiC encNat)
  have hbit : ComputableInPolyTime
      (fun p : (CNF ℕ × Clause ℕ) × ℕ ↦ if decide (p.2 ∈ p.1.2.map Prod.fst) then 1 else 0)
      (encPair encPhiC encNat) encNat :=
    hmem.ite (const 1) (const 0)
  have hrowCoeffs : ComputableInPolyTime
      (fun p : CNF ℕ × Clause ℕ ↦
        p.1.distinctVars.map fun v ↦ if decide (v ∈ p.2.map Prod.fst) then 1 else 0)
      encPhiC (encList encNat) :=
    mapWithInput hdvars_phiC hbit
  have hrow : ComputableInPolyTime
      (fun p : CNF ℕ × Clause ℕ ↦
        (p.1.distinctVars.map fun v ↦ if decide (v ∈ p.2.map Prod.fst) then 1 else 0, 1))
      encPhiC encRow :=
    hrowCoeffs.prod (const 1)
  have hrows : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.map fun c ↦
        (φ.distinctVars.map fun v ↦ if decide (v ∈ c.map Prod.fst) then 1 else 0, 1))
      encCNF (encList encRow) :=
    mapWithInput (encA := encClause encNat) (encB := encRow)
      (id' (encIn := encCNF)) hrow
  have hgood : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ LinSysInstance.mk φ.distinctVars.length
        (φ.map fun c ↦
          (φ.distinctVars.map fun v ↦ if decide (v ∈ c.map Prod.fst) then 1 else 0, 1)))
      encCNF encLinSys :=
    encLinSys_mk_polyTime hlen hrows
  unfold positiveOneInExactThreeSATToLinSys
  exact hsyn.ite hgood (const (⟨0, [([], 1)]⟩ : LinSysInstance))

private theorem clause_sum_eq_countP {p : ℕ} {φ : CNF ℕ} {c : Clause ℕ}
    (hc_mem : c ∈ φ) (hc_nodup : (c.map Prod.fst).Nodup)
    (hc_pos : ∀ l ∈ c, l.2 = true) (τ : ℕ → Bool) :
    (∑ j : Fin φ.distinctVars.length,
        (((if decide (φ.distinctVars.get j ∈ c.map Prod.fst) then 1 else 0 : ℕ) : ZMod p) *
          boolVec p (fun j ↦ τ (φ.distinctVars.get j)) j)) =
      ((c.countP (Literal.eval τ) : ℕ) : ZMod p) := by
  classical
  let vs := φ.distinctVars
  have hvs_nodup : vs.Nodup := CNF.nodup_distinctVars φ
  have hterm : ∀ j : Fin vs.length,
      (((if decide (vs.get j ∈ c.map Prod.fst) then 1 else 0 : ℕ) : ZMod p) *
        boolVec p (fun j ↦ τ (vs.get j)) j) =
      if vs.get j ∈ c.map Prod.fst ∧ τ (vs.get j) = true then (1 : ZMod p) else 0 := by
    intro j
    by_cases h1 : vs.get j ∈ c.map Prod.fst
    · cases h2 : τ (vs.get j) <;>
        simp only [h1, h2, decide_true, ↓reduceIte, Nat.cast_one, boolVec_apply, boolToZMod_false,
          boolToZMod_true, mul_zero, mul_one, and_false, and_self, Bool.false_eq_true]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul,
        false_and]
  have hsum_eq :
      (∑ j : Fin φ.distinctVars.length,
          (((if decide (φ.distinctVars.get j ∈ c.map Prod.fst) then 1 else 0 : ℕ) : ZMod p) *
            boolVec p (fun j ↦ τ (φ.distinctVars.get j)) j)) =
        ∑ j : Fin vs.length,
          if vs.get j ∈ c.map Prod.fst ∧ τ (vs.get j) = true then (1 : ZMod p) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [hsum_eq, Finset.sum_boole]
  congr 1
  -- Show the cardinality of matching indices in `vs` equals `c.countP (Literal.eval τ)`.
  have hcount_eq : c.countP (Literal.eval τ) = (c.map Prod.fst).countP τ := by
    have haux : ∀ (c' : Clause ℕ), (∀ l ∈ c', l.2 = true) →
        c'.countP (Literal.eval τ) = (c'.map Prod.fst).countP τ := by
      intro c'
      induction c' with
      | nil => intro _; simp
      | cons l ls ih =>
        intro hpos'
        have hl : l.2 = true := hpos' l (by simp)
        have hls : ∀ l' ∈ ls, l'.2 = true := fun l' hl' ↦ hpos' l' (by simp [hl'])
        simp only [List.countP_cons, List.map_cons]
        rw [ih hls]
        have hev : Literal.eval τ l = τ l.1 := by
          cases hτ : τ l.1 <;> simp [Literal.eval, hl, hτ]
        rw [hev]
    exact haux c hc_pos
  rw [hcount_eq]
  have hcard_filter : (c.map Prod.fst).countP τ =
      ((c.map Prod.fst).toFinset.filter fun v ↦ τ v = true).card := by
    have hnd_filt : ((c.map Prod.fst).filter τ).Nodup := hc_nodup.filter τ
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd_filt]
    congr 1
    ext v
    simp
  rw [hcard_filter]
  refine Finset.card_bij (fun (j : Fin vs.length) _ ↦ vs.get j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hj.1, hj.2⟩
  · intro j₁ _ j₂ _ heq
    exact (List.nodup_iff_injective_get.mp hvs_nodup) heq
  · intro v hv
    obtain ⟨hv_mem, hv_tau⟩ := Finset.mem_filter.mp hv
    have hv_c : v ∈ c.map Prod.fst := List.mem_toFinset.mp hv_mem
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv_c
    have hv_vars : l.1 ∈ φ.vars := by
      simp only [CNF.vars, List.mem_map, List.mem_flatten]
      exact ⟨l, ⟨c, hc_mem, hl⟩, rfl⟩
    have hv_dvars : l.1 ∈ vs := CNF.mem_distinctVars.mpr hv_vars
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hv_dvars
    refine ⟨j, ?_, hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj]
    exact ⟨hv_c, hv_tau⟩

/-- Correctness of the reduction `positiveOneInExactThreeSATToLinSys` for every modulus `p ≥ 4`. -/
theorem mem_linSysSat_positiveOneInExactThreeSATToLinSys_iff (p : ℕ) (hp : 4 ≤ p) (φ : CNF ℕ) :
    φ ∈ PositiveOneInExactThreeSAT ↔ positiveOneInExactThreeSATToLinSys φ ∈ LinSysSat p := by
  classical
  rw [PositiveOneInExactThreeSAT.mem_iff_syntaxCheck]
  by_cases hsyn : PositiveOneInExactThreeSAT.syntaxCheck φ = true
  · have hsyn' := (PositiveOneInExactThreeSAT.syntaxCheck_iff φ).mp hsyn
    have hpos : ∀ c ∈ φ, ∀ l ∈ c, l.2 = true := (OneSAT.positiveCheck_iff φ).mp hsyn'.2
    simp only [hsyn, true_and, positiveOneInExactThreeSATToLinSys, ↓reduceIte, OneSAT,
      Set.mem_ofPred_eq, CNF.OneSatisfiable, CNF.evalOne, List.all_eq_true, Clause.evalOne,
      beq_iff_eq, mem_linSysSat_iff]
    let inst := LinSysInstance.mk φ.distinctVars.length
      (φ.map fun c ↦
        (φ.distinctVars.map fun v ↦ if decide (v ∈ c.map Prod.fst) then 1 else 0, 1))
    change (∃ τ, ∀ c ∈ φ, c.countP (Literal.eval τ) = 1) ↔
      ∃ x : Fin inst.numVars → Bool, inst.toMatrix p *ᵥ boolVec p x = inst.toRhs p
    have hrow_eval : ∀ (τ : ℕ → Bool) (i : Fin inst.rows.length),
        (inst.toMatrix p *ᵥ boolVec p (fun j ↦ τ (φ.distinctVars.get j))) i =
          (((φ.get ⟨i.1, by simpa [inst] using i.2⟩).countP (Literal.eval τ) : ℕ) : ZMod p) := by
      intro τ i
      have hi : i.1 < φ.length := by simpa [inst] using i.2
      let c := φ.get ⟨i.1, hi⟩
      have hc_mem : c ∈ φ := List.get_mem _ _
      rw [← clause_sum_eq_countP hc_mem (hsyn'.1 c hc_mem).2 (hpos c hc_mem) τ]
      simp only [Matrix.mulVec, dotProduct, LinSysInstance.toMatrix_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hget_row : (inst.rows.get i).1 =
          φ.distinctVars.map fun v ↦ if decide (v ∈ c.map Prod.fst) then 1 else 0 := by
        simp [inst, c, List.get_eq_getElem]
      rw [hget_row, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [inst]), Option.getD_some, List.getElem_map]
      simp only [List.get_eq_getElem]
      by_cases h : φ.distinctVars[j.1] ∈ c.map Prod.fst <;> simp [h, boolVec_apply]
    have hmod_one : ∀ (c : Clause ℕ), c.length = 3 → ∀ (τ : ℕ → Bool),
        (((c.countP (Literal.eval τ) : ℕ) : ZMod p) = (1 : ZMod p)) ↔
          c.countP (Literal.eval τ) = 1 := by
      intro c hlen τ
      have hle : c.countP (Literal.eval τ) ≤ 3 := hlen ▸ List.countP_le_length
      have h1 : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := by simp
      rw [h1, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    constructor
    · rintro ⟨τ, hτ⟩
      refine ⟨fun j ↦ τ (φ.distinctVars.get j), funext fun i ↦ ?_⟩
      have hi : i.1 < φ.length := by simpa [inst] using i.2
      rw [hrow_eval τ i]
      have hget_rhs : inst.toRhs p i = (1 : ZMod p) := by
        simp [inst, LinSysInstance.toRhs_apply, List.get_eq_getElem]
      rw [hget_rhs, hmod_one _ (hsyn'.1 _ (List.get_mem _ _)).1 τ]
      exact hτ _ (List.get_mem _ _)
    · rintro ⟨x, hx⟩
      let vs := φ.distinctVars
      let τ : ℕ → Bool := fun v ↦ if h : v ∈ vs then x ⟨vs.idxOf v, List.idxOf_lt_length_of_mem h⟩
        else false
      have hτ_eq : (fun j : Fin vs.length ↦ τ (vs.get j)) = x := by
        funext j
        have hmem : vs.get j ∈ vs := List.get_mem _ _
        simp only [τ, hmem, ↓reduceDIte]
        congr 1
        apply Fin.ext
        simpa [List.get_eq_getElem] using
          List.Nodup.idxOf_getElem (CNF.nodup_distinctVars φ) j.1 j.2
      refine ⟨τ, fun c hc ↦ ?_⟩
      obtain ⟨i₀, rfl⟩ := List.mem_iff_get.mp hc
      let i : Fin inst.rows.length := ⟨i₀.1, by simp [inst]⟩
      have hi := congrFun hx i
      rw [← hτ_eq, hrow_eval τ i] at hi
      have hget_rhs : inst.toRhs p i = (1 : ZMod p) := by
        simp [inst, LinSysInstance.toRhs_apply, List.get_eq_getElem]
      rw [hget_rhs, hmod_one _ (hsyn'.1 _ (List.get_mem _ _)).1 τ] at hi
      exact hi
  · simp only [hsyn, false_and, positiveOneInExactThreeSATToLinSys, Bool.false_eq_true, ↓reduceIte,
      false_iff, mem_linSysSat_iff]
    rintro ⟨x, hx⟩
    have h0 := congrFun hx ⟨0, by decide⟩
    have hzero : (({ numVars := 0, rows := [([], 1)] } : LinSysInstance).toMatrix p *ᵥ
        boolVec p x) ⟨0, by decide⟩ = 0 := by
      simp [Matrix.mulVec, dotProduct]
    have hone : ({ numVars := 0, rows := [([], 1)] } : LinSysInstance).toRhs p ⟨0, by decide⟩ =
        (1 : ZMod p) := by
      simp [LinSysInstance.toRhs_apply]
    rw [hzero, hone] at h0
    have hne : (0 : ZMod p) ≠ (1 : ZMod p) := by
      have : NeZero p := ⟨by omega⟩
      have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
      exact zero_ne_one
    exact hne h0

/-- `LinSysSat p` is `NP`-complete for every modulus `p ≥ 4` (in particular every prime `p ≥ 5`). -/
theorem linSysSat_npComplete (p : ℕ) (hp : 4 ≤ p) : NPComplete encLinSys (LinSysSat p) := by
  refine ⟨linSysSat_mem_NP p, PositiveOneInExactThreeSAT_npComplete.2.trans ?_⟩
  exact ⟨positiveOneInExactThreeSATToLinSys,
    computableInPolyTime_positiveOneInExactThreeSATToLinSys,
    mem_linSysSat_positiveOneInExactThreeSATToLinSys_iff p hp⟩

/-- Proposition (`gacr.tex:613-615`): `LinSys^(p)` is `coNP`-complete for every prime `p ≥ 5`
(proved constructively for all `p ≥ 4` via `PositiveOneInExactThreeSAT` and complementation). -/
theorem linSys_coNPComplete (p : ℕ) (hp : 5 ≤ p) : coNPComplete encLinSys (LinSys p) :=
  (linSysSat_npComplete p (by omega)).compl

/-! ### Existence of `ECC^0_n` instances via the linear Varshamov–Gilbert bound -/

/-- The prescribed row dimension `k_n = ⌈(log_2 p)⁻¹ * n⌉ + 1` of `ECC^0_n` (`gacr.tex:617`). -/
noncomputable def eccZeroDim (p n : ℕ) : ℕ :=
  ⌈(Real.log 2 / Real.log (p : ℝ)) * (n : ℝ)⌉₊ + 1

/-- If `k > (log 2 / log p) * n`, then `2 ^ n < p ^ k`, so any `k × n` matrix over `ZMod p`
misses at least one target vector `b ∈ (ZMod p)^k` on `{0, 1}^n` (`gacr.tex:620-621`). -/
theorem exists_boolUnsat_rhs_of_rate_gt {p n k : ℕ} [Fact p.Prime]
    (hkn : (Real.log 2 / Real.log (p : ℝ)) * (n : ℝ) < (k : ℝ))
    (A : Matrix (Fin k) (Fin n) (ZMod p)) :
    ∃ b : Fin k → ZMod p, ¬ BoolSatSet (systemSpace A b : Set (LinEq p n)) := by
  have hp : p.Prime := Fact.out
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlog_lt : (n : ℝ) * Real.log 2 < (k : ℝ) * Real.log (p : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hkn hlogp_pos
    rwa [mul_right_comm, div_mul_cancel₀ _ hlogp_pos.ne', mul_comm] at hmul
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpow_real : (2 : ℝ) ^ n < (p : ℝ) ^ k := by
    have h1 : Real.log ((2 : ℝ) ^ n) < Real.log ((p : ℝ) ^ k) := by
      simpa [Real.log_pow] using hlog_lt
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp h1
  have hpow : 2 ^ n < p ^ k := by exact_mod_cast hpow_real
  have hcard_lt : Fintype.card (Fin n → Bool) < Fintype.card (Fin k → ZMod p) := by
    simpa [Fintype.card_pi, ZMod.card] using hpow
  have hnot_surj : ¬ Function.Surjective (fun x : Fin n → Bool ↦ A *ᵥ boolVec p x) := by
    intro hsurj
    exact not_le_of_gt hcard_lt (Fintype.card_le_of_surjective _ hsurj)
  have hex : ∃ b : Fin k → ZMod p, ∀ x : Fin n → Bool, A *ᵥ boolVec p x ≠ b := by
    by_contra hall
    push Not at hall
    exact hnot_surj hall
  obtain ⟨b, hb⟩ := hex
  refine ⟨b, ?_⟩
  rw [boolSatSet_systemSpace_iff]
  rintro ⟨x, hx⟩
  exact hb x hx

/-- Existence of `ECC^0_n` instances (`gacr.tex:617-624`): for every prime `p ≥ 5`, there exist
`δ > 0` and `N₀` such that for all `n ≥ N₀`, there is a 0-1 unsatisfiable instance in
`ECC_{n, k_n, d_n}` with `k_n = eccZeroDim p n` and `d_n ≥ δ * n` (hence also
`d_n ≥ δ * (n / log_2 n)` for `n ≥ 2`). -/
theorem exists_eccZero_family (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ d : ℕ, δ * (n : ℝ) ≤ (d : ℝ) ∧
        (2 ≤ n → δ * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤ (d : ℝ)) ∧
        Nonempty (ECCInstance p n (eccZeroDim p n) d) := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let r : ℝ := Real.log 2 / Real.log (p : ℝ)
  have hr_pos : 0 < r := div_pos hlog2_pos hlogp_pos
  have hr_lt_one : r < 1 := by
    rw [div_lt_one hlogp_pos]
    exact Real.log_lt_log (by norm_num) (by exact_mod_cast (show 2 < p by omega))
  have hgap_pos : 0 < (1 - r) / 2 := by linarith
  -- Use continuity of `Real.qaryEntropyBase p` at `0` (`H_p(0) = 0`) to choose `δ₀ > 0`.
  have hcont : ContinuousAt (Real.qaryEntropyBase p) 0 :=
    (Real.qaryEntropyBase_continuous p).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨η, hη_pos, hη⟩ := hcont ((1 - r) / 2) hgap_pos
  let δ₀ : ℝ := min (η / 2) (1 - (p : ℝ)⁻¹)
  have hinv_lt_one : (p : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    exact_mod_cast hp.one_lt
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (by linarith)
  have hδ₀_le : δ₀ ≤ 1 - (p : ℝ)⁻¹ := min_le_right _ _
  have hH_lt : Real.qaryEntropyBase p δ₀ < (1 - r) / 2 := by
    have hdist : dist δ₀ 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀_pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hspec := hη hdist
    rw [Real.qaryEntropyBase_zero, Real.dist_eq, sub_zero] at hspec
    exact (le_abs_self _).trans_lt hspec
  -- Choose `N₀` large enough for both `k_n ≤ n` and `(n - 1) * H_p(δ₀) < n - k_n`.
  obtain ⟨M, hM⟩ := exists_nat_gt (6 / (1 - r))
  refine ⟨δ₀ / 2, by linarith, max M 4, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_right M 4).trans hn
  have hnM : M ≤ n := (le_max_left M 4).trans hn
  have hn_real : 6 / (1 - r) < (n : ℝ) := hM.trans_le (by exact_mod_cast hnM)
  have h1mr_pos : 0 < 1 - r := by linarith
  have hn_gap : 6 < (1 - r) * (n : ℝ) := by
    have := mul_lt_mul_of_pos_left hn_real h1mr_pos
    rwa [mul_div_cancel₀ _ h1mr_pos.ne'] at this
  let k : ℕ := eccZeroDim p n
  have hk_lt_real : (k : ℝ) < r * (n : ℝ) + 2 := by
    have hceil : (⌈r * (n : ℝ)⌉₊ : ℝ) < r * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    change ((⌈r * (n : ℝ)⌉₊ + 1 : ℕ) : ℝ) < r * (n : ℝ) + 2
    push_cast
    linarith
  have hk_le_n : k ≤ n := by
    have hreal : (k : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast hreal.le
  let d : ℕ := ⌊δ₀ * ((n - 1 : ℕ) : ℝ)⌋₊ + 2
  have hd1 : 1 ≤ d := by omega
  have hd_ge_lin : (δ₀ / 2) * (n : ℝ) ≤ (d : ℝ) := by
    have hfl : δ₀ * ((n - 1 : ℕ) : ℝ) < (⌊δ₀ * ((n - 1 : ℕ) : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hd_cast : (d : ℝ) = (⌊δ₀ * ((n - 1 : ℕ) : ℝ)⌋₊ : ℝ) + 2 := by
      dsimp [d]; push_cast; rfl
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    nlinarith
  have hd_ge_log : 2 ≤ n → (δ₀ / 2) * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤ (d : ℝ) := by
    intro hn2
    have hlogb_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.logb, one_le_div hlog2_pos]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    have hdiv_le : (n : ℝ) / Real.logb 2 (n : ℝ) ≤ (n : ℝ) :=
      div_le_self (by positivity) hlogb_ge1
    exact (mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans hd_ge_lin
  -- Verify the linear Varshamov–Gilbert inequality via the $q$-ary entropy volume bound.
  have hvg : TauCeti.hammingBallVolume (Fintype.card (ZMod p)) (Fintype.card (Fin n) - 1) (d - 2) <
      Fintype.card (ZMod p) ^ (Fintype.card (Fin n) - k) := by
    rw [ZMod.card, Fintype.card_fin]
    have hball_le : (TauCeti.hammingBallVolume p (n - 1) (d - 2) : ℝ) ≤
        (p : ℝ) ^ (((n - 1 : ℕ) : ℝ) * Real.qaryEntropyBase p δ₀) := by
      refine Coding.hammingBallVolume_le_rpow_qaryEntropyBase_of_le hp2 hδ₀_pos.le hδ₀_le ?_
      have hdsub : d - 2 = ⌊δ₀ * ((n - 1 : ℕ) : ℝ)⌋₊ := by omega
      rw [hdsub]
      exact Nat.floor_le (by positivity)
    have hexp_lt : ((n - 1 : ℕ) : ℝ) * Real.qaryEntropyBase p δ₀ < ((n - k : ℕ) : ℝ) := by
      have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hH_nn : 0 ≤ Real.qaryEntropyBase p δ₀ :=
        Real.qaryEntropyBase_nonneg p hδ₀_pos.le
          (by linarith [inv_pos.mpr (show (0 : ℝ) < p by positivity)])
      have h1 : ((n - 1 : ℕ) : ℝ) * Real.qaryEntropyBase p δ₀ ≤
          (n : ℝ) * Real.qaryEntropyBase p δ₀ :=
        mul_le_mul_of_nonneg_right hn1_le hH_nn
      have h2 : (n : ℝ) * Real.qaryEntropyBase p δ₀ < (n : ℝ) * ((1 - r) / 2) :=
        mul_lt_mul_of_pos_left hH_lt (by positivity)
      have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_le_n
      linarith
    have hrpow_lt : (p : ℝ) ^ (((n - 1 : ℕ) : ℝ) * Real.qaryEntropyBase p δ₀) <
        ((p ^ (n - k) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hp.one_lt) hexp_lt
    exact_mod_cast hball_le.trans_lt hrpow_lt
  obtain ⟨C, hdim, hwt⟩ := TauCeti.LinearCode.exists_linearCode_varshamov_gilbert
    (F := ZMod p) (ι := Fin n) (k := k) (d := d) (by simpa using hk_le_n) hd1 (Or.inr hvg)
  let B : Module.Basis (Fin k) (ZMod p) C := Module.finBasisOfFinrankEq (ZMod p) C hdim
  let A : Matrix (Fin k) (Fin n) (ZMod p) := fun i j ↦ (B i : Fin n → ZMod p) j
  have hA_dist : HasMatrixMinDist A d := by
    rw [hasMatrixMinDist_iff]
    intro y hy
    let v : C := ∑ i : Fin k, y i • B i
    have hv_eq : y ᵥ* A = (v : Fin n → ZMod p) := by
      funext j
      simp [v, A, Matrix.vecMul, dotProduct, Finset.sum_apply, smul_eq_mul]
    have hv_ne : (v : Fin n → ZMod p) ≠ 0 := by
      intro h0
      have hv0 : v = 0 := Subtype.ext h0
      have hli := B.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      exact hy (funext (hli y hv0))
    rw [hv_eq]
    exact hwt v v.2 hv_ne
  have hrate : (Real.log 2 / Real.log (p : ℝ)) * (n : ℝ) < (k : ℝ) := by
    have hceil : r * (n : ℝ) ≤ (⌈r * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    change r * (n : ℝ) < ((⌈r * (n : ℝ)⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith
  obtain ⟨b, hb⟩ := exists_boolUnsat_rhs_of_rate_gt hrate A
  exact ⟨d, hd_ge_lin, hd_ge_log, ⟨⟨A, b, hA_dist, hb⟩⟩⟩

/-! ### Optimal code rate matrices -/

/-- The subspace of vectors in `(ZMod p)^n` vanishing outside `I`. -/
private def zeroOutsideSub (p : ℕ) {n : ℕ} (I : Finset (Fin n)) :
    Submodule (ZMod p) (Fin n → ZMod p) where
  carrier := {v | ∀ j, j ∉ I → v j = 0}
  add_mem' {u v} hu hv j hj := by simp [hu j hj, hv j hj]
  zero_mem' j _ := rfl
  smul_mem' c {v} hv j hj := by simp [hv j hj]

/-- Rank-nullity identity for a submodule under a linear map `f`:
`finrank (U.map f) + finrank (U ⊓ ker f) = finrank U`. -/
private theorem finrank_map_add_finrank_inf_ker {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] (U : Submodule K V) (f : V →ₗ[K] W) :
    Module.finrank K (U.map f) + Module.finrank K (U ⊓ LinearMap.ker f : Submodule K V) =
      Module.finrank K U := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (f.domRestrict U)
  have hrange : LinearMap.range (f.domRestrict U) = U.map f := by
    ext w
    simp [Submodule.mem_map]
  have hker : Module.finrank K (LinearMap.ker (f.domRestrict U)) =
      Module.finrank K (U ⊓ LinearMap.ker f : Submodule K V) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun ⟨⟨v, hvU⟩, hker⟩ ↦ ⟨v, ⟨hvU, hker⟩⟩
        invFun := fun ⟨v, hvU, hker⟩ ↦ ⟨⟨v, hvU⟩, hker⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [hrange, hker] at hrn
  exact hrn

/-- Construction of an optimal code rate ECC instance (Section 4, `gacr.tex:646-660`): given any
`k × n` generator matrix `M` of minimum distance `≥ d ≥ 1` and rate `k / n > (log_2 p)⁻¹`,
choosing a nonempty coordinate subset `I₀` maximizing `dim(shortened code on I₀) / |I₀|` yields an
instance `(A, b) ∈ ECC_{n', k', d}` with `1 ≤ n' ≤ n`, `k' / n' > (log_2 p)⁻¹`, and
`IsOptimalCodeRate p A`. -/
theorem exists_optimalCodeRate_eccInstance {p n k d : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (hd : 1 ≤ d)
    (M : Matrix (Fin k) (Fin n) (ZMod p)) (hM : HasMatrixMinDist M d)
    (hrate : Real.log 2 / Real.log (p : ℝ) < (k : ℝ) / (n : ℝ)) :
    ∃ n' k' : ℕ, 1 ≤ n' ∧ n' ≤ n ∧
      (Real.log 2 / Real.log (p : ℝ)) * (n' : ℝ) < (k' : ℝ) ∧
      ∃ inst : ECCInstance p n' k' d, IsOptimalCodeRate p inst.mat := by
  classical
  let W : Finset (Fin n) → Submodule (ZMod p) (Fin n → ZMod p) :=
    fun I ↦ M.generatedBy ⊓ zeroOutsideSub p I
  let S : Finset (Finset (Fin n)) := Finset.univ.filter Finset.Nonempty
  have huniv_mem : (Finset.univ : Finset (Fin n)) ∈ S := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩
  obtain ⟨I₀, hI₀_mem, hI₀_max⟩ :=
    Finset.exists_max_image S (fun I ↦ (Module.finrank (ZMod p) (W I) : ℝ) / (I.card : ℝ))
      ⟨Finset.univ, huniv_mem⟩
  have hI₀_ne : I₀.Nonempty := (Finset.mem_filter.mp hI₀_mem).2
  set n' := I₀.card
  set k' := Module.finrank (ZMod p) (W I₀)
  have hn'1 : 1 ≤ n' := Finset.Nonempty.card_pos hI₀_ne
  have hn'le : n' ≤ n := by
    simpa [n'] using Finset.card_le_univ I₀
  have hW_univ : W Finset.univ = M.generatedBy := by
    ext v
    simp [W, zeroOutsideSub]
  have hM_rank : Module.finrank (ZMod p) M.generatedBy = k := by
    rw [Matrix.finrank_generatedBy, (hM.linearIndependent_rows hd).rank_matrix, Fintype.card_fin]
  have hratio_ge : (k : ℝ) / (n : ℝ) ≤ (k' : ℝ) / (n' : ℝ) := by
    have hmax := hI₀_max Finset.univ huniv_mem
    rw [hW_univ, hM_rank, Finset.card_univ, Fintype.card_fin] at hmax
    exact hmax
  have hrate' : Real.log 2 / Real.log (p : ℝ) < (k' : ℝ) / (n' : ℝ) := hrate.trans_le hratio_ge
  have hrate'_mul : (Real.log 2 / Real.log (p : ℝ)) * (n' : ℝ) < (k' : ℝ) := by
    have hn'_pos : (0 : ℝ) < (n' : ℝ) := by positivity
    exact (lt_div_iff₀ hn'_pos).mp hrate'
  -- Build generator matrix `A : Matrix (Fin k') (Fin n') (ZMod p)` for `W I₀` restricted to `I₀`.
  let e : Fin n' ≃ I₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe I₀)).symm
  let B : Module.Basis (Fin k') (ZMod p) (W I₀) :=
    Module.finBasisOfFinrankEq (ZMod p) (W I₀) rfl
  let A : Matrix (Fin k') (Fin n') (ZMod p) := fun r j ↦ (B r : Fin n → ZMod p) (e j).1
  have hvec_eq : ∀ y : Fin k' → ZMod p, ∀ j : Fin n',
      (y ᵥ* A) j = ((∑ r : Fin k', y r • B r : W I₀) : Fin n → ZMod p) (e j).1 := by
    intro y j
    simp [A, Matrix.vecMul, dotProduct, Finset.sum_apply, smul_eq_mul]
  have hA_dist : HasMatrixMinDist A d := by
    rw [hasMatrixMinDist_iff]
    intro y hy
    let v : W I₀ := ∑ r : Fin k', y r • B r
    have hv_ne : (v : Fin n → ZMod p) ≠ 0 := by
      intro h0
      have hv0 : v = 0 := Subtype.ext h0
      have hli := B.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      exact hy (funext (hli y hv0))
    have hv_mem : (v : Fin n → ZMod p) ∈ M.generatedBy := v.2.1
    have hv_zero : ∀ i : Fin n, i ∉ I₀ → (v : Fin n → ZMod p) i = 0 := v.2.2
    have hnorm_eq : hammingNorm (y ᵥ* A) = hammingNorm (v : Fin n → ZMod p) := by
      simp only [hammingNorm]
      refine Finset.card_bij (fun (j : Fin n') _ ↦ (e j).1) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rwa [← hvec_eq y j]
      · intro j₁ _ j₂ _ heq
        exact e.injective (Subtype.ext heq)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hiI₀ : i ∈ I₀ := by
          by_contra hnot
          exact hi (hv_zero i hnot)
        refine ⟨e.symm ⟨i, hiI₀⟩, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvec_eq, Equiv.apply_symm_apply]
        exact hi
    rw [hnorm_eq]
    rw [Matrix.generatedBy_def] at hv_mem
    obtain ⟨z, hz⟩ := hv_mem
    rw [Matrix.vecMulLinear_apply] at hz
    have hz_ne : z ≠ 0 := fun h0 ↦ hv_ne (by rw [← hz, h0, Matrix.zero_vecMul])
    rw [← hz]
    exact hM.le_hammingNorm hz_ne
  obtain ⟨b, hb⟩ := exists_boolUnsat_rhs_of_rate_gt hrate'_mul A
  refine ⟨n', k', hn'1, hn'le, hrate'_mul, ⟨A, b, hA_dist, hb⟩, ?_⟩
  -- Prove `IsOptimalCodeRate p A`.
  rw [isOptimalCodeRate_iff]
  intro J
  let J₀ : Finset (Fin n) := J.image (fun j ↦ (e j).1)
  have hJ₀_sub : J₀ ⊆ I₀ := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact (e j).2
  have hJ₀_card : J₀.card = J.card := by
    refine Finset.card_image_of_injective J fun j₁ j₂ h ↦ e.injective (Subtype.ext h)
  -- Identify `A.generatedBy.map (coordRestrictLin p J)` with `(W I₀).map (coordRestrictLin p J₀)`.
  have hmap_finrank :
      Module.finrank (ZMod p) (A.generatedBy.map (coordRestrictLin p J)) =
        Module.finrank (ZMod p) ((W I₀).map (coordRestrictLin p J₀)) := by
    let eJ : J ≃ J₀ :=
      Equiv.ofBijective
        (fun j : J ↦ (⟨(e j.1).1, Finset.mem_image.mpr ⟨j.1, j.2, rfl⟩⟩ : J₀))
        ⟨fun j₁ j₂ h ↦
            Subtype.ext (e.injective (Subtype.ext (congrArg (Subtype.val (p := (· ∈ J₀))) h))),
          fun ⟨i, hi⟩ ↦ by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
            exact ⟨⟨j, hj⟩, rfl⟩⟩
    let φ : (J → ZMod p) ≃ₗ[ZMod p] (J₀ → ZMod p) :=
      { toFun := fun u i ↦ u (eJ.symm i)
        invFun := fun w j ↦ w (eJ j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun u ↦ funext fun j ↦ by simp
        right_inv := fun w ↦ funext fun i ↦ by simp }
    have himage : (A.generatedBy.map (coordRestrictLin p J)).map φ.toLinearMap =
        (W I₀).map (coordRestrictLin p J₀) := by
      ext w
      simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, Matrix.generatedBy_def]
      constructor
      · rintro ⟨_, ⟨_, ⟨y, rfl⟩, rfl⟩, rfl⟩
        refine ⟨(∑ r : Fin k', y r • B r : W I₀).1, (∑ r : Fin k', y r • B r : W I₀).2, ?_⟩
        funext i
        simp only [coordRestrictLin_apply, φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.vecMulLinear_apply]
        have hsymm : (e (eJ.symm i).1).1 = i.1 :=
          congrArg (Subtype.val (p := (· ∈ J₀))) (eJ.apply_symm_apply i)
        rw [hvec_eq, hsymm]
      · rintro ⟨v, hv, rfl⟩
        let y : Fin k' → ZMod p := B.repr ⟨v, hv⟩
        have hy_sum : (∑ r : Fin k', y r • B r : W I₀) = ⟨v, hv⟩ := B.sum_repr ⟨v, hv⟩
        refine ⟨coordRestrictLin p J (y ᵥ* A), ⟨y ᵥ* A, ⟨y, rfl⟩, rfl⟩, ?_⟩
        funext i
        simp only [coordRestrictLin_apply, φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        have hsymm : (e (eJ.symm i).1).1 = i.1 :=
          congrArg (Subtype.val (p := (· ∈ J₀))) (eJ.apply_symm_apply i)
        rw [hvec_eq, hy_sum, hsymm]
    rw [← himage]
    exact LinearEquiv.finrank_eq (φ.submoduleMap _)
  rw [hmap_finrank]
  have hker_eq : (W I₀ ⊓ LinearMap.ker (coordRestrictLin p J₀) : Submodule (ZMod p) _) =
      W (I₀ \ J₀) := by
    ext v
    simp only [W, Submodule.mem_inf, LinearMap.mem_ker, zeroOutsideSub, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hvM, hvI₀⟩, hvJ₀⟩
      refine ⟨hvM, fun i hi ↦ ?_⟩
      by_cases hiI₀ : i ∈ I₀
      · have hiJ₀ : i ∈ J₀ := by tauto
        simpa using congrFun hvJ₀ ⟨i, hiJ₀⟩
      · exact hvI₀ i hiI₀
    · rintro ⟨hvM, hvsdiff⟩
      refine ⟨⟨hvM, fun i hi ↦ hvsdiff i (by tauto)⟩, funext fun ⟨i, hiJ₀⟩ ↦ ?_⟩
      simpa [coordRestrictLin_apply] using hvsdiff i (by tauto)
  have hrn := finrank_map_add_finrank_inf_ker (W I₀) (coordRestrictLin p J₀)
  rw [hker_eq] at hrn
  by_cases hrem : (I₀ \ J₀).Nonempty
  · have hrem_mem : I₀ \ J₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrem⟩
    have hrem_le : (Module.finrank (ZMod p) (W (I₀ \ J₀)) : ℝ) / ((I₀ \ J₀).card : ℝ) ≤
        (k' : ℝ) / (n' : ℝ) := hI₀_max (I₀ \ J₀) hrem_mem
    have hrem_card : ((I₀ \ J₀).card : ℝ) = (n' : ℝ) - (J.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hJ₀_sub, hJ₀_card,
        Nat.cast_sub (hJ₀_card ▸ Finset.card_le_card hJ₀_sub)]
    have hrem_pos : (0 : ℝ) < (n' : ℝ) - (J.card : ℝ) := by
      rw [← hrem_card]
      exact_mod_cast Finset.Nonempty.card_pos hrem
    have hrem_mul : (Module.finrank (ZMod p) (W (I₀ \ J₀)) : ℝ) ≤
        ((k' : ℝ) / (n' : ℝ)) * ((n' : ℝ) - (J.card : ℝ)) := by
      rw [hrem_card] at hrem_le
      exact (div_le_iff₀ hrem_pos).mp hrem_le
    have hrnR : (Module.finrank (ZMod p) ((W I₀).map (coordRestrictLin p J₀)) : ℝ) +
        (Module.finrank (ZMod p) (W (I₀ \ J₀)) : ℝ) = (k' : ℝ) := by
      exact_mod_cast hrn
    have hn'_ne : (n' : ℝ) ≠ 0 := by positivity
    have hstep : ((k' : ℝ) / (n' : ℝ)) * (J.card : ℝ) ≤
        (Module.finrank (ZMod p) ((W I₀).map (coordRestrictLin p J₀)) : ℝ) := by
      have hid : (k' : ℝ) - ((k' : ℝ) / (n' : ℝ)) * ((n' : ℝ) - (J.card : ℝ)) =
          ((k' : ℝ) / (n' : ℝ)) * (J.card : ℝ) := by
        field_simp [hn'_ne]
        ring
      linarith
    exact (mul_le_mul_of_nonneg_right hrate'.le (by positivity)).trans hstep
  · have hempty : I₀ \ J₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrem
    have hJ₀_eq : J₀ = I₀ :=
      Finset.Subset.antisymm hJ₀_sub (Finset.sdiff_eq_empty_iff_subset.mp hempty)
    have hW_empty : W ∅ = ⊥ := by
      ext v
      simp only [W, Submodule.mem_inf, zeroOutsideSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Finset.notMem_empty, not_false_eq_true,
        forall_const, Submodule.mem_bot]
      exact ⟨fun h ↦ funext h.2, fun h ↦ by subst h; exact ⟨Submodule.zero_mem _, fun _ ↦ rfl⟩⟩
    rw [hempty, hW_empty, finrank_bot, add_zero] at hrn
    have hcard_eq : J.card = n' := by rw [← hJ₀_card, hJ₀_eq]
    rw [hrn, hcard_eq]
    exact hrate'_mul.le

/-! ### Conjecture `\ref{robuConjSimpler}` implies Conjecture `\ref{robuConj}` -/

/-- Implication at `gacr.tex:665`: Conjecture `\ref{robuConjSimpler}` implies Conjecture
`\ref{robuConj}`. -/
theorem simplerRobustnessConjecture_imp_robustnessConjecture (p : ℕ) [Fact p.Prime] :
    SimplerRobustnessConjecture p → RobustnessConjecture p := by
  intro hsim
  rw [simplerRobustnessConjecture_iff] at hsim
  rw [robustnessConjecture_iff]
  rcases hsim with ⟨ε, hε, hsim⟩
  intro C N
  let c_p : ℝ := Real.log 2 / Real.log (p : ℝ)
  have hδ_pos : 0 < c_p - ε := sub_pos.mpr hε
  let C' : ℝ := max C 0 / (c_p - ε) + 1
  obtain ⟨n, hn, k, d, s, inst, hopt, hsd, hs_log, hB⟩ := hsim C' (max N 2)
  have hnN : N ≤ n := (le_max_left N 2).trans hn
  have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  let r : ℕ := ⌈(c_p - ε) * (s : ℝ)⌉₊
  refine ⟨n, hnN, k, d, s, r, inst, hsd, ?_, ?_⟩
  · have hC'_mul : max C 0 ≤ (c_p - ε) * C' := by
      have : (c_p - ε) * C' = max C 0 + (c_p - ε) := by
        dsimp [C']
        field_simp [hδ_pos.ne']
      linarith
    have h1 : C * Real.log (n : ℝ) ≤ (max C 0) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) hlogn_nn
    have h2 : (max C 0) * Real.log (n : ℝ) ≤ ((c_p - ε) * C') * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hC'_mul hlogn_nn
    have h3 : (c_p - ε) * (C' * Real.log (n : ℝ)) ≤ (c_p - ε) * (s : ℝ) :=
      mul_le_mul_of_nonneg_left hs_log hδ_pos.le
    have h4 : (c_p - ε) * (s : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
    linarith
  · -- Verify `IsRobust p inst.mat inst.rhs s r`.
    rw [isRobust_iff]
    intro ρ G hsupp hGF hG_unsat _
    have hd1 : 1 ≤ d := by omega
    let F := systemSpace inst.mat inst.rhs
    let B := G.map (LinEq.restrictLin ρ)
    have hB_le : B ≤ F.map (LinEq.restrictLin ρ) := Submodule.map_mono hGF
    have hB_dim : (k : ℝ) - ε * (s : ℝ) ≤ (Module.finrank (ZMod p) B : ℝ) :=
      hB ρ B hsupp hB_le hG_unsat
    have hB_le_G : Module.finrank (ZMod p) B ≤ Module.finrank (ZMod p) G :=
      Submodule.finrank_map_le _ _
    -- Since `d ≥ 1`, `linearPart` is injective on `F` and hence on `G ≤ F`.
    have hF_minW : HasMinWeight F d := inst.minDist.hasMinWeight_systemSpace inst.rhs
    have hinjF : Function.Injective ((LinEq.linearPart p n).domRestrict F) :=
      hF_minW.linearPart_injOn hd1
    have hinjG : Function.Injective ((LinEq.linearPart p n).domRestrict G) := by
      intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
      have heq := hinjF (a₁ := ⟨e₁, hGF he₁⟩) (a₂ := ⟨e₂, hGF he₂⟩) h
      exact Subtype.ext (congrArg (Subtype.val (p := (· ∈ F))) heq)
    let U : Submodule (ZMod p) (Fin n → ZMod p) := G.map (LinEq.linearPart p n)
    let V : Submodule (ZMod p) (Fin n → ZMod p) := inst.mat.generatedBy
    have hUV : U ≤ V := by
      dsimp only [U, V]
      rw [← map_linearPart_systemSpace inst.mat inst.rhs]
      exact Submodule.map_mono hGF
    have hU_dim : Module.finrank (ZMod p) U = Module.finrank (ZMod p) G := by
      have hrange : LinearMap.range ((LinEq.linearPart p n).domRestrict G) = U := by
        ext v; simp [U, Submodule.mem_map]
      rw [← hrange]
      exact LinearMap.finrank_range_of_inj hinjG
    have hV_dim : Module.finrank (ZMod p) V = k := by
      rw [Matrix.finrank_generatedBy, (inst.minDist.linearIndependent_rows hd1).rank_matrix,
        Fintype.card_fin]
    let res := coordRestrictLin p ρ.supp
    have hrnU := finrank_map_add_finrank_inf_ker U res
    have hrnV := finrank_map_add_finrank_inf_ker V res
    have hker_le : Module.finrank (ZMod p) (U ⊓ LinearMap.ker res : Submodule (ZMod p) _) ≤
        Module.finrank (ZMod p) (V ⊓ LinearMap.ker res : Submodule (ZMod p) _) :=
      Submodule.finrank_mono (inf_le_inf_right _ hUV)
    have hopt_s : c_p * (s : ℝ) ≤ (Module.finrank (ZMod p) (V.map res) : ℝ) := by
      simpa [c_p, hsupp, V, res] using (isOptimalCodeRate_iff p inst.mat).mp hopt ρ.supp
    have hU_ge : (k : ℝ) - ε * (s : ℝ) ≤ (Module.finrank (ZMod p) U : ℝ) := by
      rw [hU_dim]
      exact hB_dim.trans (by exact_mod_cast hB_le_G)
    have hrnUR : (Module.finrank (ZMod p) (U.map res) : ℝ) +
        (Module.finrank (ZMod p) (U ⊓ LinearMap.ker res : Submodule (ZMod p) _) : ℝ) =
        (Module.finrank (ZMod p) U : ℝ) := by exact_mod_cast hrnU
    have hrnVR : (Module.finrank (ZMod p) (V.map res) : ℝ) +
        (Module.finrank (ZMod p) (V ⊓ LinearMap.ker res : Submodule (ZMod p) _) : ℝ) =
        (k : ℝ) := by
      rw [hV_dim] at hrnV
      exact_mod_cast hrnV
    have hkerR : (Module.finrank (ZMod p) (U ⊓ LinearMap.ker res : Submodule (ZMod p) _) : ℝ) ≤
        (Module.finrank (ZMod p) (V ⊓ LinearMap.ker res : Submodule (ZMod p) _) : ℝ) := by
      exact_mod_cast hker_le
    have hfinal : (c_p - ε) * (s : ℝ) ≤ (Module.finrank (ZMod p) (U.map res) : ℝ) := by
      linarith
    exact Nat.ceil_le.mpr hfinal

end Papers.arxiv_2202_08214
