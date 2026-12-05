module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kafshdar Goharshady, S. Hitarth,
   Fatemeh Mohammadi, Harshit J Motwani, "Template-based Program Synthesis using Stellensätze",
   arXiv:2209.03602, https://arxiv.org/abs/2209.03602. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Primitives
public import Papers.arxiv_2209_03602.TransitionSystem
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strong NP-Hardness of Linear/Affine TBSP (Section 4.2)

This module formalizes the strong NP-hardness result of Section 4 (`sec:complexity`,
`main.tex:1017-1036`) of *Template-based Program Synthesis using Stellensätze*
(`arXiv:2209.03602`):

- `LinearSPTSData`: raw representation of linear/affine SPTS instances encoded with **unary**
  variable counts, location indices (`encUnary`), and signed integer coefficients (`encIntUnary`).
- `LinearSPTSData.toSPTS` and `LinearSPTSData.isLinear`: semantic interpretation as a genuine
  `SPTS` whose every invariant and transition polynomial has `totalDegree ≤ 1`.
- `LinearTBSP`: the decision problem of deciding whether a linear/affine SPTS admits a template
  valuation making it inductively valid.
- `threeSATToLinearSPTS`: the polynomial-time many-one reduction from `Cslib.Complexity.ThreeSAT`
  to unary-encoded `LinearTBSP`, using the `if (2 xᵢ - 1 > 0) xᵢ = 1 else xᵢ = 0` gadget of
  `main.tex:1022-1035`.
- `linearTBSP_npHard`: **Strong NP-hardness** of `LinearTBSP` under `encLinearSPTS`.

## Main definitions

* `Papers.arxiv_2209_03602.LinearSPTSData`, `encLinearSPTS`, `LinearTBSP`,
  `threeSATToLinearSPTS`.

## Main results

* `Papers.arxiv_2209_03602.LinearSPTSData.isLinear`: every polynomial in `LinearSPTSData.toSPTS`
  is linear/affine (`totalDegree ≤ 1`).
* `Papers.arxiv_2209_03602.mem_ThreeSAT_iff_linearTBSP`: faithfulness of the 3SAT reduction.
* `Papers.arxiv_2209_03602.computableInPolyTime_threeSATToLinearSPTS`: polynomial-time
  computability under unary encoding `encLinearSPTS`.
* `Papers.arxiv_2209_03602.polyTimeReducible_ThreeSAT_LinearTBSP`,
  `Papers.arxiv_2209_03602.linearTBSP_npHard`: strong NP-hardness of linear/affine TBSP.
-/

namespace Papers.arxiv_2209_03602

open MvPolynomial Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Part 1: Unary-Encoded Linear/Affine SPTS Instances and Semantics -/

section LinearSPTS

/-- A raw linear state inequality: `(consts, progTerms, tmplTerms, isStrict)` representing
`consts.sum + ∑ (j, c) ∈ progTerms, c * x_j + ∑ (j, c) ∈ tmplTerms, c * t_j ⋈ 0`. -/
abbrev RawStateIneq := List ℤ × List (ℕ × ℤ) × List (ℕ × ℤ) × Bool

/-- A raw linear transition inequality: `(consts, preTerms, postTerms, tmplTerms, isStrict)`
representing `consts.sum + ∑ c * x_j + ∑ c * x'_j + ∑ c * t_j ⋈ 0`. -/
abbrev RawTransIneq := List ℤ × List (ℕ × ℤ) × List (ℕ × ℤ) × List (ℕ × ℤ) × Bool

/-- A raw linear transition `(src, dst, relCube)` (single conjunctive guard/update cube). -/
abbrev RawLinearTrans := ℕ × ℕ × List RawTransIneq

/-- Raw representation of a linear/affine SPTS with unary-encoded counts, indices, and signed
integer coefficients. -/
@[ext]
structure LinearSPTSData where
  /-- Number of program variables `n`. -/
  numVars : ℕ
  /-- Number of template variables `m`. -/
  numTmpl : ℕ
  /-- Upper location index (`Fin (numLocs + 1)` locations). -/
  numLocs : ℕ
  /-- Initial location index `ℓ₀`. -/
  loc₀ : ℕ
  /-- Final location index `ℓ_f`. -/
  locf : ℕ
  /-- Conjunctive linear pre-condition `θ₀`. -/
  theta₀ : List RawStateIneq
  /-- Conjunctive linear post-condition `θ_f`. -/
  thetaf : List RawStateIneq
  /-- Finite list of linear transitions `𝒯`. -/
  transitions : List RawLinearTrans
  /-- Cutset location indices `𝒞`. -/
  cutset : List ℕ

/-- Unary encoding of a `RawStateIneq` (`encUnary` for indices, `encIntUnary` for coefficients). -/
abbrev encRawStateIneq : RawStateIneq ↪ List Bool :=
  encPair (encList encIntUnary)
    (encPair (encList (encPair encUnary encIntUnary))
      (encPair (encList (encPair encUnary encIntUnary)) encBool))

/-- Unary encoding of a `RawTransIneq` (`encUnary` for indices, `encIntUnary` for coefficients). -/
abbrev encRawTransIneq : RawTransIneq ↪ List Bool :=
  encPair (encList encIntUnary)
    (encPair (encList (encPair encUnary encIntUnary))
      (encPair (encList (encPair encUnary encIntUnary))
        (encPair (encList (encPair encUnary encIntUnary)) encBool)))

/-- Unary encoding of a `RawLinearTrans`. -/
abbrev encRawLinearTrans : RawLinearTrans ↪ List Bool :=
  encPair encUnary (encPair encUnary (encList encRawTransIneq))

/-- Tuple representation matching `encLinearSPTS`. -/
abbrev LinearSPTSTuple :=
  ℕ × ℕ × ℕ × ℕ × ℕ × List RawStateIneq × List RawStateIneq × List RawLinearTrans × List ℕ

/-- Unary tuple encoding for `LinearSPTSTuple` (all counts, indices, and integer coefficients are
encoded in **unary** via `encUnary` and `encIntUnary`, capturing Strong NP-hardness). -/
abbrev encLinearSPTSTuple : LinearSPTSTuple ↪ List Bool :=
  encPair encUnary
    (encPair encUnary
      (encPair encUnary
        (encPair encUnary
          (encPair encUnary
            (encPair (encList encRawStateIneq)
              (encPair (encList encRawStateIneq)
                (encPair (encList encRawLinearTrans) (encList encUnary))))))))

/-- Convert `LinearSPTSData` to its tuple view. -/
@[expose] def LinearSPTSData.toTuple (d : LinearSPTSData) : LinearSPTSTuple :=
  (d.numVars, d.numTmpl, d.numLocs, d.loc₀, d.locf, d.theta₀, d.thetaf, d.transitions, d.cutset)

/-- Unary encoding of `LinearSPTSData` (Strong NP-hardness input encoding). -/
@[expose] def encLinearSPTS : LinearSPTSData ↪ List Bool :=
  ⟨fun d ↦ encLinearSPTSTuple d.toTuple, fun a b h ↦ by
    have ht := encLinearSPTSTuple.injective h
    cases a; cases b
    simp only [LinearSPTSData.toTuple, Prod.mk.injEq] at ht
    rcases ht with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl⟩

/-- Interpret a `RawStateIneq` as a linear/affine `SymIneq n m`. -/
@[expose] noncomputable def rawStateIneqToSym {n m : ℕ} (e : RawStateIneq) : SymIneq n m :=
  let cPoly : SymPoly n m := C (C ((e.1.sum : ℤ) : ℝ))
  let pPoly : SymPoly n m :=
    (e.2.1.map fun p ↦ if h : p.1 < n then C (C (p.2 : ℝ)) * X ⟨p.1, h⟩ else 0).sum
  let tPoly : SymPoly n m :=
    (e.2.2.1.map fun p ↦ if h : p.1 < m then C (C (p.2 : ℝ) * X ⟨p.1, h⟩) else 0).sum
  ⟨cPoly + pPoly + tPoly, if e.2.2.2 then .gt else .ge⟩

/-- Interpret a `RawTransIneq` as a linear/affine `SymIneq (n + n) m`. -/
@[expose] noncomputable def rawTransIneqToSym {n m : ℕ} (e : RawTransIneq) : SymIneq (n + n) m :=
  let cPoly : SymPoly (n + n) m := C (C ((e.1.sum : ℤ) : ℝ))
  let prePoly : SymPoly (n + n) m :=
    (e.2.1.map fun p ↦
      if h : p.1 < n then C (C (p.2 : ℝ)) * X (Fin.castAdd n ⟨p.1, h⟩) else 0).sum
  let postPoly : SymPoly (n + n) m :=
    (e.2.2.1.map fun p ↦
      if h : p.1 < n then C (C (p.2 : ℝ)) * X (Fin.natAdd n ⟨p.1, h⟩) else 0).sum
  let tPoly : SymPoly (n + n) m :=
    (e.2.2.2.1.map fun p ↦ if h : p.1 < m then C (C (p.2 : ℝ) * X ⟨p.1, h⟩) else 0).sum
  ⟨cPoly + prePoly + postPoly + tPoly, if e.2.2.2.2 then .gt else .ge⟩

private theorem eval_rawStateIneqToSym {n m : ℕ} (tval : Fin m → ℝ) (x : Fin n → ℝ)
    (e : RawStateIneq) :
    eval x ((rawStateIneqToSym e).instantiate tval).poly =
      ((e.1.sum : ℤ) : ℝ) +
      (e.2.1.map fun p ↦ if h : p.1 < n then (p.2 : ℝ) * x ⟨p.1, h⟩ else 0).sum +
      (e.2.2.1.map fun p ↦ if h : p.1 < m then (p.2 : ℝ) * tval ⟨p.1, h⟩ else 0).sum := by
  have hsum : ∀ {α : Type} (l : List α) (f : α → SymPoly n m),
      eval x (SymPoly.instantiate tval (l.map f).sum) =
        (l.map fun a ↦ eval x (SymPoly.instantiate tval (f a))).sum := by
    intro α l f
    induction l with
    | nil => simp
    | cons a rest ih => simp [ih]
  simp only [rawStateIneqToSym, SymIneq.instantiate_poly, map_add, hsum]
  congr 1
  · congr 1
    · simp
    · congr 1; apply List.map_congr_left; intro p _
      split_ifs <;> simp
  · congr 1; apply List.map_congr_left; intro p _
    split_ifs <;> simp

private theorem eval_rawTransIneqToSym {n m : ℕ} (tval : Fin m → ℝ) (v w : Fin n → ℝ)
    (e : RawTransIneq) :
    eval (Fin.append v w) ((rawTransIneqToSym e).instantiate tval).poly =
      ((e.1.sum : ℤ) : ℝ) +
      (e.2.1.map fun p ↦ if h : p.1 < n then (p.2 : ℝ) * v ⟨p.1, h⟩ else 0).sum +
      (e.2.2.1.map fun p ↦ if h : p.1 < n then (p.2 : ℝ) * w ⟨p.1, h⟩ else 0).sum +
      (e.2.2.2.1.map fun p ↦ if h : p.1 < m then (p.2 : ℝ) * tval ⟨p.1, h⟩ else 0).sum := by
  have hsum : ∀ {α : Type} (l : List α) (f : α → SymPoly (n + n) m),
      eval (Fin.append v w) (SymPoly.instantiate tval (l.map f).sum) =
        (l.map fun a ↦ eval (Fin.append v w) (SymPoly.instantiate tval (f a))).sum := by
    intro α l f
    induction l with
    | nil => simp
    | cons a rest ih => simp [ih]
  simp only [rawTransIneqToSym, SymIneq.instantiate_poly, map_add, hsum]
  congr 1
  · congr 1
    · congr 1
      · simp
      · congr 1; apply List.map_congr_left; intro p _
        split_ifs
        · simp only [map_mul, SymPoly.instantiate_C, SymPoly.instantiate_X, eval_C, eval_X,
            Fin.append_left]
        · simp
    · congr 1; apply List.map_congr_left; intro p _
      split_ifs
      · simp only [map_mul, SymPoly.instantiate_C, SymPoly.instantiate_X, eval_C, eval_X,
          Fin.append_right]
      · simp
  · congr 1; apply List.map_congr_left; intro p _
    split_ifs <;> simp

private theorem satisfies_rawStateIneqToSym {n m : ℕ} (tval : Fin m → ℝ) (x : Fin n → ℝ)
    (e : RawStateIneq) :
    ((rawStateIneqToSym e).instantiate tval).Satisfies x ↔
      (if e.2.2.2 then CmpOp.gt else CmpOp.ge).holds
        (((e.1.sum : ℤ) : ℝ) +
          (e.2.1.map fun p ↦ if h : p.1 < n then (p.2 : ℝ) * x ⟨p.1, h⟩ else 0).sum +
          (e.2.2.1.map fun p ↦ if h : p.1 < m then (p.2 : ℝ) * tval ⟨p.1, h⟩ else 0).sum) := by
  rw [PolyIneq.satisfies_iff, eval_rawStateIneqToSym]; rfl

private theorem satisfies_rawTransIneqToSym {n m : ℕ} (tval : Fin m → ℝ) (v w : Fin n → ℝ)
    (e : RawTransIneq) :
    ((rawTransIneqToSym e).instantiate tval).Satisfies (Fin.append v w) ↔
      (if e.2.2.2.2 then CmpOp.gt else CmpOp.ge).holds
        (((e.1.sum : ℤ) : ℝ) +
          (e.2.1.map fun p ↦ if h : p.1 < n then (p.2 : ℝ) * v ⟨p.1, h⟩ else 0).sum +
          (e.2.2.1.map fun p ↦ if h : p.1 < n then (p.2 : ℝ) * w ⟨p.1, h⟩ else 0).sum +
          (e.2.2.2.1.map fun p ↦ if h : p.1 < m then (p.2 : ℝ) * tval ⟨p.1, h⟩ else 0).sum) := by
  rw [PolyIneq.satisfies_iff, eval_rawTransIneqToSym]; rfl

private theorem eval_polyDNF_rawState {n m : ℕ} (tval : Fin m → ℝ) (x : Fin n → ℝ)
    (l : List RawStateIneq) :
    PolyDNF.eval x (SymDNF.instantiate tval [l.map rawStateIneqToSym]) ↔
      ∀ e ∈ l, ((rawStateIneqToSym (n := n) (m := m) e).instantiate tval).Satisfies x := by
  simp only [SymDNF.instantiate_cons, SymDNF.instantiate_nil, PolyDNF.eval_cons, PolyDNF.eval_nil,
    or_false, PolyCube.eval_iff, List.map_map, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Function.comp_apply]

private theorem eval_polyDNF_rawTrans {n m : ℕ} (tval : Fin m → ℝ) (v w : Fin n → ℝ)
    (l : List RawTransIneq) :
    PolyDNF.eval (Fin.append v w) (SymDNF.instantiate tval [l.map rawTransIneqToSym]) ↔
      ∀ e ∈ l,
        ((rawTransIneqToSym (n := n) (m := m) e).instantiate tval).Satisfies (Fin.append v w) := by
  simp only [SymDNF.instantiate_cons, SymDNF.instantiate_nil, PolyDNF.eval_cons, PolyDNF.eval_nil,
    or_false, PolyCube.eval_iff, List.map_map, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Function.comp_apply]

/-- Semantic interpretation of a well-formed `LinearSPTSData` (with distinct initial and final
locations modulo `numLocs + 1`) as a genuine `SPTS`. -/
@[expose] noncomputable def LinearSPTSData.toSPTS (d : LinearSPTSData)
    (hne : d.loc₀ % (d.numLocs + 1) ≠ d.locf % (d.numLocs + 1)) :
    SPTS d.numVars d.numTmpl (Fin (d.numLocs + 1)) :=
  let l₀ : Fin (d.numLocs + 1) := ⟨d.loc₀ % (d.numLocs + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  let lf : Fin (d.numLocs + 1) := ⟨d.locf % (d.numLocs + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  let θ₀ : SymDNF d.numVars d.numTmpl := [d.theta₀.map rawStateIneqToSym]
  let θf : SymDNF d.numVars d.numTmpl := [d.thetaf.map rawStateIneqToSym]
  { loc₀ := l₀
    locf := lf
    theta₀ := θ₀
    thetaf := θf
    transitions := d.transitions.map fun τ ↦
      ⟨⟨τ.1 % (d.numLocs + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
       ⟨τ.2.1 % (d.numLocs + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
       [τ.2.2.map rawTransIneqToSym]⟩
    cutset := {l₀, lf} ∪ (d.cutset.map fun l ↦
      ⟨l % (d.numLocs + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩).toFinset
    inv := fun l ↦ if l = l₀ then θ₀ else if l = lf then θf else [ [] ]
    loc₀_mem_cutset := by simp
    locf_mem_cutset := by simp
    inv_loc₀ := by simp
    inv_locf := by
      have hfl : lf ≠ l₀ := fun h ↦ hne (congrArg Fin.val h).symm
      simp [hfl] }

private theorem totalDegree_list_sum_le {σ : Type*} {R : Type*} [CommSemiring R]
    (l : List (MvPolynomial σ R)) {D : ℕ} (hl : ∀ p ∈ l, p.totalDegree ≤ D) :
    l.sum.totalDegree ≤ D := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    simp only [List.sum_cons]
    exact le_trans (totalDegree_add _ _) (max_le (hl p (List.mem_cons_self ..))
      (ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)))

/-- Every instantiated polynomial in `LinearSPTSData.toSPTS` is **linear/affine**
(`totalDegree ≤ 1`), witnessing that `LinearTBSP` captures linear/affine SPTSs (`main.tex:1017`). -/
theorem LinearSPTSData.isLinear (d : LinearSPTSData)
    (hne : d.loc₀ % (d.numLocs + 1) ≠ d.locf % (d.numLocs + 1)) (tval : Fin d.numTmpl → ℝ) :
    (∀ l : Fin (d.numLocs + 1), ∀ c ∈ ((d.toSPTS hne).instantiate tval).inv l,
      ∀ e ∈ c, e.poly.totalDegree ≤ 1) ∧
    (∀ τ ∈ ((d.toSPTS hne).instantiate tval).transitions, ∀ c ∈ τ.rel,
      ∀ e ∈ c, e.poly.totalDegree ≤ 1) := by
  have hst : ∀ (e : RawStateIneq),
      ((rawStateIneqToSym (n := d.numVars) (m := d.numTmpl) e).instantiate tval).poly.totalDegree ≤
        1 := by
    intro e
    simp only [rawStateIneqToSym, SymIneq.instantiate_poly, map_add, map_list_sum, List.map_map]
    refine le_trans (totalDegree_add _ _)
      (max_le (le_trans (totalDegree_add _ _) (max_le ?_ ?_)) ?_)
    · simp only [SymPoly.instantiate_C, totalDegree_C, Nat.zero_le]
    · refine totalDegree_list_sum_le _ fun p hp ↦ ?_
      simp only [List.mem_map, Function.comp_apply] at hp
      obtain ⟨q, _, rfl⟩ := hp
      split_ifs with h
      · simp only [map_mul, SymPoly.instantiate_C, SymPoly.instantiate_X, eval_C]
        exact le_trans (totalDegree_mul _ _) (by rw [totalDegree_C, totalDegree_X])
      · simp
    · refine totalDegree_list_sum_le _ fun p hp ↦ ?_
      simp only [List.mem_map, Function.comp_apply] at hp
      obtain ⟨q, _, rfl⟩ := hp
      split_ifs with h
      · simp only [SymPoly.instantiate_C, totalDegree_C, Nat.zero_le]
      · simp
  have htr : ∀ (e : RawTransIneq),
      ((rawTransIneqToSym (n := d.numVars) (m := d.numTmpl) e).instantiate tval).poly.totalDegree ≤
        1 := by
    intro e
    simp only [rawTransIneqToSym, SymIneq.instantiate_poly, map_add, map_list_sum, List.map_map]
    refine le_trans (totalDegree_add _ _) (max_le (le_trans (totalDegree_add _ _)
      (max_le (le_trans (totalDegree_add _ _) (max_le ?_ ?_)) ?_)) ?_)
    · simp only [SymPoly.instantiate_C, totalDegree_C, Nat.zero_le]
    · refine totalDegree_list_sum_le _ fun p hp ↦ ?_
      simp only [List.mem_map, Function.comp_apply] at hp
      obtain ⟨q, _, rfl⟩ := hp
      split_ifs with h
      · simp only [map_mul, SymPoly.instantiate_C, SymPoly.instantiate_X, eval_C]
        exact le_trans (totalDegree_mul _ _) (by rw [totalDegree_C, totalDegree_X])
      · simp
    · refine totalDegree_list_sum_le _ fun p hp ↦ ?_
      simp only [List.mem_map, Function.comp_apply] at hp
      obtain ⟨q, _, rfl⟩ := hp
      split_ifs with h
      · simp only [map_mul, SymPoly.instantiate_C, SymPoly.instantiate_X, eval_C]
        exact le_trans (totalDegree_mul _ _) (by rw [totalDegree_C, totalDegree_X])
      · simp
    · refine totalDegree_list_sum_le _ fun p hp ↦ ?_
      simp only [List.mem_map, Function.comp_apply] at hp
      obtain ⟨q, _, rfl⟩ := hp
      split_ifs with h
      · simp only [SymPoly.instantiate_C, totalDegree_C, Nat.zero_le]
      · simp
  constructor
  · intro l c hc e he
    simp only [LinearSPTSData.toSPTS, SPTS.instantiate_inv] at hc
    split_ifs at hc
    · simp only [SymDNF.instantiate_cons, SymDNF.instantiate_nil, List.mem_singleton] at hc
      subst hc
      simp only [List.mem_map] at he
      obtain ⟨_, ⟨r, _, rfl⟩, rfl⟩ := he
      exact hst r
    · simp only [SymDNF.instantiate_cons, SymDNF.instantiate_nil, List.mem_singleton] at hc
      subst hc
      simp only [List.mem_map] at he
      obtain ⟨_, ⟨r, _, rfl⟩, rfl⟩ := he
      exact hst r
    · simp only [SymDNF.instantiate_cons, SymDNF.instantiate_nil, List.mem_singleton] at hc
      subst hc; simp at he
  · intro τ hτ c hc e he
    simp only [LinearSPTSData.toSPTS, SPTS.instantiate_transitions, List.mem_map] at hτ
    obtain ⟨_, ⟨r, _, rfl⟩, rfl⟩ := hτ
    simp only [SymTransition.instantiate_rel, SymDNF.instantiate_cons, SymDNF.instantiate_nil,
      List.mem_singleton] at hc
    subst hc
    simp only [List.mem_map] at he
    obtain ⟨_, ⟨q, _, rfl⟩, rfl⟩ := he
    exact htr q

/-- The decision variant of **Linear/Affine TBSP** (`main.tex:1009, 1017`): the set of
unary-encoded linear SPTS instances with distinct initial and final locations that admit a
template valuation making the resulting PTS inductively valid. -/
def LinearTBSP : Set LinearSPTSData :=
  { d | ∃ h : d.loc₀ % (d.numLocs + 1) ≠ d.locf % (d.numLocs + 1), (d.toSPTS h).IsSolvable }

end LinearSPTS

/-! ### Part 2: Polynomial-Time Reduction from `ThreeSAT` to Unary `LinearTBSP` -/

section Reduction

/-- Fixed unsolvable linear SPTS emitted on malformed (width `> 3`) CNF inputs. -/
@[expose] def unsatLinearSPTSTuple : LinearSPTSTuple :=
  (0, 0, 1, 0, 1, [], [([-1], [], [], true)], [(0, 1, [])], [0, 1])

/-- Build the `then`/`else` linear transition pair for variable `i < k` (`main.tex:1025-1033`):
- `then`: `2 x_i - 1 > 0 ∧ x'_i = 1 ∧ (∀ j ≠ i, x'_j = x_j)`
- `else`: `1 - 2 x_i ≥ 0 ∧ x'_i = 0 ∧ (∀ j ≠ i, x'_j = x_j)`. -/
@[expose] def branchPairTrans (k i : ℕ) : List RawLinearTrans :=
  let frame : List RawTransIneq :=
    ((List.range k).filter (fun j ↦ j != i)).flatMap fun j ↦
      [([], [(j, -1)], [(j, 1)], [], false), ([], [(j, 1)], [(j, -1)], [], false)]
  let thenIneqs : List RawTransIneq :=
    ([(-1 : ℤ)], [(i, 2)], [], [], true) ::
    ([(-1 : ℤ)], [], [(i, 1)], [], false) ::
    ([(1 : ℤ)], [], [(i, -1)], [], false) :: frame
  let elseIneqs : List RawTransIneq :=
    ([(1 : ℤ)], [(i, -2)], [], [], false) ::
    ([], [], [(i, 1)], [], false) ::
    ([], [], [(i, -1)], [], false) :: frame
  [(i, i + 1, thenIneqs), (i, i + 1, elseIneqs)]

/-- Tuple form of the §4.2 reduction from `ThreeSAT` to `LinearTBSP` (`main.tex:1017-1036`). -/
@[expose] def threeSATToLinearSPTSTuple (φ : CNF ℕ) : LinearSPTSTuple :=
  if φ.all (fun c ↦ decide (c.length ≤ 3)) then
    let vs := φ.vars
    let k := vs.length
    let theta₀ : List RawStateIneq :=
      (List.range k).flatMap fun i ↦
        [([], [(i, 1)], [(i, -1)], false), ([], [(i, -1)], [(i, 1)], false)]
    let thetaf : List RawStateIneq :=
      φ.map fun c ↦
        ((-1 : ℤ) :: c.map (fun l ↦ if l.2 then (0 : ℤ) else 2),
         c.map (fun l ↦ (vs.idxOf l.1, if l.2 then (2 : ℤ) else -2)),
         [], true)
    let idStep : RawLinearTrans :=
      (k, k + 1, (List.range k).flatMap fun j ↦
        [([], [(j, -1)], [(j, 1)], [], false), ([], [(j, 1)], [(j, -1)], [], false)])
    let transitions : List RawLinearTrans :=
      (List.range k).flatMap (branchPairTrans k) ++ [idStep]
    (k, k, k + 1, 0, k + 1, theta₀, thetaf, transitions, [0, k + 1])
  else
    unsatLinearSPTSTuple

/-- The §4.2 polynomial-time reduction from `ThreeSAT` to `LinearTBSP` (`main.tex:1017-1036`). -/
@[expose] def threeSATToLinearSPTS (φ : CNF ℕ) : LinearSPTSData :=
  let t := threeSATToLinearSPTSTuple φ
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
   t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2⟩

private theorem eval_clause_ineq {k : ℕ} (vs : List ℕ) (hk : vs.length = k)
    (c : Clause ℕ) (hc : ∀ l ∈ c, l.1 ∈ vs) (b : Fin k → Bool) :
    ((((-1 : ℤ) :: c.map (fun l ↦ if l.2 then (0 : ℤ) else 2)).sum : ℤ) : ℝ) +
    ((c.map (fun l ↦ (vs.idxOf l.1, if l.2 then (2 : ℤ) else -2))).map
      fun p ↦ if h : p.1 < k then (p.2 : ℝ) * (if b ⟨p.1, h⟩ then (1 : ℝ) else 0) else 0).sum =
      2 * ((c.countP fun l ↦
        (if h : vs.idxOf l.1 < k then b ⟨vs.idxOf l.1, h⟩ else false) == l.2 : ℕ) : ℝ) - 1 := by
  induction c with
  | nil => simp
  | cons l rest ih =>
    have hl : l.1 ∈ vs := hc l (List.mem_cons_self ..)
    have hidx : vs.idxOf l.1 < k := by rw [← hk]; exact List.idxOf_lt_length_iff.2 hl
    have ih' := ih fun l' hl' ↦ hc l' (List.mem_cons_of_mem _ hl')
    simp only [List.map_cons, List.sum_cons, Int.cast_add, List.countP_cons, hidx, ↓reduceDIte]
      at ih' ⊢
    cases b ⟨vs.idxOf l.1, hidx⟩ <;> cases l.2 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, beq_iff_eq,
        Bool.true_eq_false, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Int.cast_ofNat,
        Int.cast_neg, Int.cast_zero, mul_one, mul_zero] at ih' ⊢ <;> linarith

/-- Helper building the well-formed linear SPTS for a valid 3SAT formula `φ`. -/
private abbrev satSPTSData (φ : CNF ℕ) : LinearSPTSData :=
  let vs := φ.vars
  let k := vs.length
  { numVars := k
    numTmpl := k
    numLocs := k + 1
    loc₀ := 0
    locf := k + 1
    theta₀ := (List.range k).flatMap fun i ↦
      [([], [(i, 1)], [(i, -1)], false), ([], [(i, -1)], [(i, 1)], false)]
    thetaf := φ.map fun c ↦
      ((-1 : ℤ) :: c.map (fun l ↦ if l.2 then (0 : ℤ) else 2),
       c.map (fun l ↦ (vs.idxOf l.1, if l.2 then (2 : ℤ) else -2)),
       [], true)
    transitions := (List.range k).flatMap (branchPairTrans k) ++
      [(k, k + 1, (List.range k).flatMap fun j ↦
        [([], [(j, -1)], [(j, 1)], [], false), ([], [(j, 1)], [(j, -1)], [], false)])]
    cutset := [0, k + 1] }

private theorem satSPTSData_hne (φ : CNF ℕ) :
    (satSPTSData φ).loc₀ % ((satSPTSData φ).numLocs + 1) ≠
      (satSPTSData φ).locf % ((satSPTSData φ).numLocs + 1) := by
  simp [Nat.mod_eq_of_lt (Nat.lt_succ_self (φ.vars.length + 1))]

private theorem satisfiable_iff_satSPTSData_solvable (φ : CNF ℕ) :
    φ.Satisfiable ↔ ((satSPTSData φ).toSPTS (satSPTSData_hne φ)).IsSolvable := by
  let Γ : SPTS φ.vars.length φ.vars.length (Fin (φ.vars.length + 2)) :=
    (satSPTSData φ).toSPTS (satSPTSData_hne φ)
  have hl0_eq :
      (⟨0 % (φ.vars.length + 1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (φ.vars.length + 2)) =
        0 := by ext; simp
  have hlf_eq :
      (⟨(φ.vars.length + 1) % (φ.vars.length + 1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ :
        Fin (φ.vars.length + 2)) = Fin.last (φ.vars.length + 1) := by
    ext; exact Nat.mod_eq_of_lt (by omega)
  have hcutset : ∀ tval : Fin φ.vars.length → ℝ,
      (Γ.instantiate tval).cutset = {0, Fin.last (φ.vars.length + 1)} := by
    intro tval
    ext l
    simp only [Γ, LinearSPTSData.toSPTS, SPTS.instantiate_cutset, hl0_eq, hlf_eq, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro (h | ⟨r, rfl | rfl, rfl⟩)
      · exact h
      · exact Or.inl hl0_eq
      · exact Or.inr hlf_eq
    · intro h; exact Or.inl h
  have htrans_step : ∀ (tval : Fin φ.vars.length → ℝ)
      (τ : PTSTransition φ.vars.length (Fin (φ.vars.length + 2))),
      τ ∈ (Γ.instantiate tval).transitions →
        τ.dst.1 = τ.src.1 + 1 ∧ τ.src.1 ≤ φ.vars.length := by
    intro tval τ hτ
    simp only [Γ, LinearSPTSData.toSPTS, SPTS.instantiate_transitions, List.mem_map,
      List.mem_append, List.mem_flatMap, List.mem_range, List.mem_singleton] at hτ
    obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hτ
    rcases hr with ⟨i, hi, hr⟩ | rfl
    · simp only [branchPairTrans, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
      · simp [Nat.mod_eq_of_lt (by omega : i < φ.vars.length + 1 + 1),
          Nat.mod_eq_of_lt (by omega : i + 1 < φ.vars.length + 1 + 1)]
        omega
    · simp [Nat.mod_eq_of_lt (by omega : φ.vars.length < φ.vars.length + 1 + 1),
        Nat.mod_eq_of_lt (by omega : φ.vars.length + 1 < φ.vars.length + 1 + 1)]
  have htheta₀_iff : ∀ (tval v : Fin φ.vars.length → ℝ),
      PolyDNF.eval v ((Γ.instantiate tval).inv 0) ↔ v = tval := by
    intro tval v
    have hinv0 : (Γ.instantiate tval).inv 0 =
        SymDNF.instantiate tval [(satSPTSData φ).theta₀.map rawStateIneqToSym] := by
      simp only [Γ, LinearSPTSData.toSPTS, SPTS.instantiate_inv, hl0_eq, ↓reduceIte]
    rw [hinv0, eval_polyDNF_rawState]
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h
      ext ⟨i, hi⟩
      have h1 := (satisfies_rawStateIneqToSym tval v _).1 (h _ ⟨i, hi, Or.inl rfl⟩)
      have h2 := (satisfies_rawStateIneqToSym tval v _).1 (h _ ⟨i, hi, Or.inr rfl⟩)
      simp only [Bool.false_eq_true, ↓reduceIte, CmpOp.holds_ge, List.sum_nil, Int.cast_zero,
        List.map_cons, List.map_nil, List.sum_cons, hi, ↓reduceDIte, Int.cast_one, Int.cast_neg,
        one_mul, neg_mul, add_zero, zero_add] at h1 h2
      linarith
    · rintro rfl e ⟨i, hi, rfl | rfl⟩ <;>
      · rw [satisfies_rawStateIneqToSym]
        simp only [Bool.false_eq_true, ↓reduceIte, CmpOp.holds_ge, List.sum_nil, Int.cast_zero,
          List.map_cons, List.map_nil, List.sum_cons, hi, ↓reduceDIte, Int.cast_one, Int.cast_neg,
          one_mul, neg_mul, add_zero, zero_add]
        linarith
  have htrans_sem : ∀ (tval : Fin φ.vars.length → ℝ)
      (τ : PTSTransition φ.vars.length (Fin (φ.vars.length + 2)))
      (_ : τ ∈ (Γ.instantiate tval).transitions) (v w : Fin φ.vars.length → ℝ),
      PolyDNF.eval (Fin.append v w) τ.rel →
        (∀ j : Fin φ.vars.length, j.1 ≠ τ.src.1 → w j = v j) ∧
        (∀ h : τ.src.1 < φ.vars.length,
          w ⟨τ.src.1, h⟩ = if decide (1 / 2 < v ⟨τ.src.1, h⟩) then 1 else 0) := by
    intro tval τ hτ v w hrel
    simp only [Γ, LinearSPTSData.toSPTS, SPTS.instantiate_transitions, List.mem_map,
      List.mem_append, List.mem_flatMap, List.mem_range, List.mem_singleton] at hτ
    obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hτ
    rcases hr with ⟨i, hi, hr⟩ | rfl
    · have hsrc_val :
          (⟨i % (φ.vars.length + 1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ :
            Fin (φ.vars.length + 2)).1 = i :=
        Nat.mod_eq_of_lt (by omega)
      simp only [branchPairTrans, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · change PolyDNF.eval (Fin.append v w)
          (SymDNF.instantiate tval [List.map rawTransIneqToSym _]) at hrel
        rw [eval_polyDNF_rawTrans] at hrel
        have hgrd := (satisfies_rawTransIneqToSym tval v w _).1 (hrel _ (List.mem_cons_self ..))
        have hset1 := (satisfies_rawTransIneqToSym tval v w _).1
          (hrel _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        have hset2 := (satisfies_rawTransIneqToSym tval v w _).1
          (hrel _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        simp only [↓reduceIte, Bool.false_eq_true, CmpOp.holds_gt, CmpOp.holds_ge, List.sum_cons,
          List.sum_nil, List.map_cons, List.map_nil, hi, ↓reduceDIte, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, add_zero, one_mul, neg_mul] at hgrd hset1 hset2
        refine ⟨fun j hj ↦ ?_, fun _ ↦ ?_⟩
        · have hne_ji : j.1 ≠ i := by simpa [hsrc_val] using hj
          have hmem_f : j.1 ∈ (List.range φ.vars.length).filter (fun m ↦ m != i) := by
            simp [List.mem_filter, List.mem_range, j.2, bne_iff_ne, hne_ji]
          have hf1 := (satisfies_rawTransIneqToSym tval v w _).1
            (hrel _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j.1, hmem_f, List.mem_cons_self ..⟩)))))
          have hf2 := (satisfies_rawTransIneqToSym tval v w _).1
            (hrel _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_flatMap.2
                ⟨j.1, hmem_f, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)))))
          simp only [Bool.false_eq_true, ↓reduceIte, CmpOp.holds_ge, List.sum_nil, List.map_cons,
            List.map_nil, List.sum_cons, j.2, ↓reduceDIte, Int.cast_zero, Int.cast_neg,
            Int.cast_one, neg_mul, one_mul, add_zero, zero_add] at hf1 hf2
          linarith
        · have hgt : (1 / 2 : ℝ) < v ⟨i, hi⟩ := by linarith
          simp only [SymTransition.instantiate_src, hsrc_val, decide_eq_true hgt, ↓reduceIte]
          linarith
      · change PolyDNF.eval (Fin.append v w)
          (SymDNF.instantiate tval [List.map rawTransIneqToSym _]) at hrel
        rw [eval_polyDNF_rawTrans] at hrel
        have hgrd := (satisfies_rawTransIneqToSym tval v w _).1 (hrel _ (List.mem_cons_self ..))
        have hset1 := (satisfies_rawTransIneqToSym tval v w _).1
          (hrel _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        have hset2 := (satisfies_rawTransIneqToSym tval v w _).1
          (hrel _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        simp only [Bool.false_eq_true, ↓reduceIte, CmpOp.holds_ge, List.sum_cons, List.sum_nil,
          List.map_cons, List.map_nil, hi, ↓reduceDIte, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, add_zero, zero_add, one_mul, neg_mul] at hgrd hset1 hset2
        refine ⟨fun j hj ↦ ?_, fun _ ↦ ?_⟩
        · have hne_ji : j.1 ≠ i := by simpa [hsrc_val] using hj
          have hmem_f : j.1 ∈ (List.range φ.vars.length).filter (fun m ↦ m != i) := by
            simp [List.mem_filter, List.mem_range, j.2, bne_iff_ne, hne_ji]
          have hf1 := (satisfies_rawTransIneqToSym tval v w _).1
            (hrel _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j.1, hmem_f, List.mem_cons_self ..⟩)))))
          have hf2 := (satisfies_rawTransIneqToSym tval v w _).1
            (hrel _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_flatMap.2
                ⟨j.1, hmem_f, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)))))
          simp only [Bool.false_eq_true, ↓reduceIte, CmpOp.holds_ge, List.sum_nil, List.map_cons,
            List.map_nil, List.sum_cons, j.2, ↓reduceDIte, Int.cast_zero, Int.cast_neg,
            Int.cast_one, neg_mul, one_mul, add_zero, zero_add] at hf1 hf2
          linarith
        · have hnot : ¬ (1 / 2 : ℝ) < v ⟨i, hi⟩ := by linarith
          simp only [SymTransition.instantiate_src, hsrc_val, decide_eq_false hnot,
            Bool.false_eq_true, ↓reduceIte]
          linarith
    · have hsrc_val :
          (⟨φ.vars.length % (φ.vars.length + 1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ :
            Fin (φ.vars.length + 2)).1 = φ.vars.length :=
        Nat.mod_eq_of_lt (by omega)
      change PolyDNF.eval (Fin.append v w) (SymDNF.instantiate tval [List.map rawTransIneqToSym _])
        at hrel
      rw [eval_polyDNF_rawTrans] at hrel
      refine ⟨fun j _ ↦ ?_, fun hlt ↦ by simp [hsrc_val] at hlt⟩
      have hf1 := (satisfies_rawTransIneqToSym tval v w _).1
        (hrel _ (List.mem_flatMap.2 ⟨j.1, List.mem_range.2 j.2, List.mem_cons_self ..⟩))
      have hf2 := (satisfies_rawTransIneqToSym tval v w _).1
        (hrel _ (List.mem_flatMap.2
          ⟨j.1, List.mem_range.2 j.2, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩))
      simp only [Bool.false_eq_true, ↓reduceIte, CmpOp.holds_ge, List.sum_nil, List.map_cons,
        List.map_nil, List.sum_cons, j.2, ↓reduceDIte, Int.cast_zero, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul, add_zero, zero_add] at hf1 hf2
      linarith
  have hchain_sem : ∀ (tval : Fin φ.vars.length → ℝ)
      (π : List (PTSTransition φ.vars.length (Fin (φ.vars.length + 2))))
      (a b : Fin (φ.vars.length + 2)) (_ : (Γ.instantiate tval).IsChain a b π)
      (v v' : Fin φ.vars.length → ℝ),
      PTS.PathRel π v v' →
        a.1 ≤ b.1 ∧
        (∀ j : Fin φ.vars.length, j.1 < a.1 ∨ b.1 ≤ j.1 → v' j = v j) ∧
        (∀ j : Fin φ.vars.length, a.1 ≤ j.1 → j.1 < b.1 →
          v' j = if decide (1 / 2 < v j) then 1 else 0) := by
    intro tval π
    induction π with
    | nil =>
      intro a b hch v v' hrel
      rw [PTS.pathRel_nil] at hrel
      subst hch; subst hrel
      exact ⟨le_rfl, fun _ _ ↦ rfl, fun _ h1 h2 ↦ by omega⟩
    | cons τ rest ih =>
      intro a b ⟨hmem, hsrc, hrest⟩ v v' ⟨w, hτ, hprel⟩
      obtain ⟨hdst, hle⟩ := htrans_step tval τ hmem
      obtain ⟨hpres, hround⟩ := htrans_sem tval τ hmem v w hτ
      obtain ⟨hab, hout, hin⟩ := ih τ.dst b hrest w v' hprel
      subst hsrc
      refine ⟨by omega, fun j hj ↦ ?_, fun j h1 h2 ↦ ?_⟩
      · rcases hj with hlt | hge
        · rw [hout j (Or.inl (by omega)), hpres j (by omega)]
        · rw [hout j (Or.inr hge), hpres j (by omega)]
      · by_cases heq : j.1 = τ.src.1
        · have hj_eq : j = ⟨τ.src.1, by omega⟩ := by ext; exact heq
          rw [hout j (Or.inl (by omega)), hj_eq]
          exact hround (by omega)
        · rw [hin j (by omega) h2, hpres j heq]
  have hex_path : ∀ (tval : Fin φ.vars.length → ℝ),
      ∃ π : List (PTSTransition φ.vars.length (Fin (φ.vars.length + 2))),
        (Γ.instantiate tval).IsBasicPath 0 (Fin.last (φ.vars.length + 1)) π ∧
        PTS.PathRel π tval (fun j ↦ if decide (1 / 2 < tval j) then 1 else 0) := by
    intro tval
    let stateAt (t : ℕ) : Fin φ.vars.length → ℝ := fun j ↦
      if j.1 < t then (if decide (1 / 2 < tval j) then 1 else 0) else tval j
    have hsuf : ∀ (d r : ℕ) (hrem : φ.vars.length + 1 - r = d) (hr : r ≤ φ.vars.length + 1),
        ∃ π : List (PTSTransition φ.vars.length (Fin (φ.vars.length + 2))),
          (Γ.instantiate tval).IsChain ⟨r, by omega⟩ (Fin.last (φ.vars.length + 1)) π ∧
          (∀ v ∈ internalVertices π, v.1 ≠ 0 ∧ v.1 ≠ φ.vars.length + 1) ∧
          PTS.PathRel π (stateAt r) (stateAt (φ.vars.length + 1)) := by
      intro d
      induction d with
      | zero =>
        intro r hrem hr
        have hrk : r = φ.vars.length + 1 := by omega
        subst hrk
        exact ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
      | succ d ih =>
        intro r hrem hr
        obtain ⟨πrest, hch_rest, hint_rest, hrel_rest⟩ := ih (r + 1) (by omega) (by omega)
        by_cases hrk : r = φ.vars.length
        · subst hrk
          let τr : RawLinearTrans :=
            (φ.vars.length, φ.vars.length + 1, (List.range φ.vars.length).flatMap fun j ↦
              [([], [(j, -1)], [(j, 1)], [], false), ([], [(j, 1)], [(j, -1)], [], false)])
          let τc : PTSTransition φ.vars.length (Fin (φ.vars.length + 2)) :=
            (SymTransition.mk ⟨φ.vars.length % (φ.vars.length + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩
              ⟨(φ.vars.length + 1) % (φ.vars.length + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩
              [τr.2.2.map rawTransIneqToSym]).instantiate tval
          have hsrc_c : τc.src = ⟨φ.vars.length, by omega⟩ := by
            ext; simp [τc, Nat.mod_eq_of_lt (by omega : φ.vars.length < φ.vars.length + 2)]
          have hdst_c : τc.dst = ⟨φ.vars.length + 1, by omega⟩ := by
            ext; simp [τc, Nat.mod_eq_of_lt (by omega : φ.vars.length + 1 < φ.vars.length + 2)]
          have hmem_c : τc ∈ (Γ.instantiate tval).transitions := by
            simp only [Γ, LinearSPTSData.toSPTS, SPTS.instantiate_transitions, List.mem_map,
              List.mem_append, List.mem_singleton]
            exact ⟨_, ⟨τr, Or.inr rfl, rfl⟩, rfl⟩
          have hπ_nil : πrest = [] := by
            cases πrest with
            | nil => rfl
            | cons τ₂ _ =>
              obtain ⟨_, hle₂⟩ := htrans_step tval τ₂ hch_rest.1
              have := hch_rest.2.1; rw [this] at hle₂; simp at hle₂
          subst hπ_nil
          refine ⟨[τc], ⟨hmem_c, hsrc_c, by rw [hdst_c]; exact hch_rest⟩,
            fun _ h ↦ False.elim (List.not_mem_nil h), ⟨stateAt (φ.vars.length + 1), ?_, rfl⟩⟩
          change PolyDNF.eval (Fin.append (stateAt φ.vars.length) (stateAt (φ.vars.length + 1)))
            (SymDNF.instantiate tval [τr.2.2.map rawTransIneqToSym])
          rw [eval_polyDNF_rawTrans]
          simp only [τr, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
            or_false]
          rintro e ⟨j, hj, rfl | rfl⟩ <;>
          · rw [satisfies_rawTransIneqToSym]
            simp only [Bool.false_eq_true, ↓reduceIte, CmpOp.holds_ge, List.sum_nil, List.map_cons,
              List.map_nil, List.sum_cons, hj, ↓reduceDIte, Int.cast_zero, Int.cast_neg,
              Int.cast_one, neg_mul, one_mul, add_zero, zero_add, stateAt,
              show j < φ.vars.length + 1 by omega]
            linarith
        · have hr_lt : r < φ.vars.length := by omega
          let useThen : Bool := decide (1 / 2 < tval ⟨r, hr_lt⟩)
          let frame : List RawTransIneq :=
            ((List.range φ.vars.length).filter (fun j ↦ j != r)).flatMap fun j ↦
              [([], [(j, -1)], [(j, 1)], [], false), ([], [(j, 1)], [(j, -1)], [], false)]
          let τr : RawLinearTrans :=
            if useThen then
              (r, r + 1,
                ([(-1 : ℤ)], [(r, 2)], [], [], true) ::
                ([(-1 : ℤ)], [], [(r, 1)], [], false) ::
                ([(1 : ℤ)], [], [(r, -1)], [], false) :: frame)
            else
              (r, r + 1,
                ([(1 : ℤ)], [(r, -2)], [], [], false) ::
                ([], [], [(r, 1)], [], false) ::
                ([], [], [(r, -1)], [], false) :: frame)
          have hτr_mem : τr ∈ branchPairTrans φ.vars.length r := by
            unfold τr branchPairTrans; split_ifs <;> simp [frame]
          let τc : PTSTransition φ.vars.length (Fin (φ.vars.length + 2)) :=
            (SymTransition.mk ⟨τr.1 % (φ.vars.length + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩
              ⟨τr.2.1 % (φ.vars.length + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩
              [τr.2.2.map rawTransIneqToSym]).instantiate tval
          have hsrc_c : τc.src = ⟨r, by omega⟩ := by
            ext; simp only [τc, τr, SymTransition.instantiate_src]
            split_ifs <;> (dsimp; exact Nat.mod_eq_of_lt (by omega))
          have hdst_c : τc.dst = ⟨r + 1, by omega⟩ := by
            ext; simp only [τc, τr, SymTransition.instantiate_dst]
            split_ifs <;> (dsimp; exact Nat.mod_eq_of_lt (by omega))
          have hmem_c : τc ∈ (Γ.instantiate tval).transitions := by
            simp only [Γ, LinearSPTSData.toSPTS, SPTS.instantiate_transitions, List.mem_map,
              List.mem_append, List.mem_flatMap, List.mem_range]
            exact ⟨_, ⟨τr, Or.inl ⟨r, hr_lt, hτr_mem⟩, rfl⟩, rfl⟩
          refine ⟨τc :: πrest, ⟨hmem_c, hsrc_c, by rw [hdst_c]; exact hch_rest⟩, ?_,
            ⟨stateAt (r + 1), ?_, hrel_rest⟩⟩
          · intro v hv
            cases πrest with
            | nil => simp at hv
            | cons _ _ =>
              simp only [internalVertices_cons_cons, List.mem_cons] at hv
              rcases hv with rfl | hv'
              · rw [hdst_c]; dsimp; omega
              · exact hint_rest v hv'
          · change PolyDNF.eval (Fin.append (stateAt r) (stateAt (r + 1)))
              (SymDNF.instantiate tval [τr.2.2.map rawTransIneqToSym])
            rw [eval_polyDNF_rawTrans]
            by_cases hgt : 1 / 2 < tval ⟨r, hr_lt⟩
            · have hu : useThen = true := decide_eq_true hgt
              simp only [τr, hu, ↓reduceIte, List.mem_cons]
              rintro e (rfl | rfl | rfl | hf)
              · rw [satisfies_rawTransIneqToSym]
                simp only [↓reduceIte, CmpOp.holds_gt, List.sum_cons, List.sum_nil, List.map_cons,
                  List.map_nil, hr_lt, ↓reduceDIte, stateAt, lt_irrefl, Int.cast_neg, Int.cast_one,
                  Int.cast_ofNat, add_zero]
                linarith
              · rw [satisfies_rawTransIneqToSym]
                simp only [Bool.false_eq_true, ↓reduceIte, CmpOp.holds_ge, List.sum_cons,
                  List.sum_nil, List.map_cons, List.map_nil, hr_lt, ↓reduceDIte, stateAt,
                  Nat.lt_succ_self, decide_eq_true hgt, Int.cast_neg, Int.cast_one, add_zero,
                  one_mul]
                linarith
              · rw [satisfies_rawTransIneqToSym]
                simp only [Bool.false_eq_true, ↓reduceIte, CmpOp.holds_ge, List.sum_cons,
                  List.sum_nil, List.map_cons, List.map_nil, hr_lt, ↓reduceDIte, stateAt,
                  Nat.lt_succ_self, decide_eq_true hgt, Int.cast_neg, Int.cast_one, add_zero,
                  neg_mul, one_mul]
                linarith
              · simp only [frame, List.mem_flatMap, List.mem_filter, List.mem_range, bne_iff_ne,
                  List.mem_cons, List.not_mem_nil, or_false] at hf
                rcases hf with ⟨j, ⟨hj_lt, hj_ne⟩, rfl | rfl⟩ <;>
                · have hiff : (j < r) ↔ (j < r + 1) := by omega
                  rw [satisfies_rawTransIneqToSym]
                  simp only [Bool.false_eq_true, ↓reduceIte, CmpOp.holds_ge, List.sum_nil,
                    List.map_cons, List.map_nil, List.sum_cons, hj_lt, ↓reduceDIte, stateAt,
                    Int.cast_zero, Int.cast_neg, Int.cast_one, neg_mul, one_mul, add_zero, zero_add,
                    hiff]
                  linarith
            · have hu : useThen = false := decide_eq_false hgt
              simp only [τr, hu, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
              rintro e (rfl | rfl | rfl | hf)
              · rw [satisfies_rawTransIneqToSym]
                simp only [Bool.false_eq_true, ↓reduceIte, CmpOp.holds_ge, List.sum_cons,
                  List.sum_nil, List.map_cons, List.map_nil, hr_lt, ↓reduceDIte, stateAt,
                  lt_irrefl, Int.cast_neg, Int.cast_one, Int.cast_ofNat, add_zero]
                linarith
              · rw [satisfies_rawTransIneqToSym]
                simp only [Bool.false_eq_true, ↓reduceIte, CmpOp.holds_ge, List.sum_nil,
                  List.map_cons, List.map_nil, List.sum_cons, hr_lt, ↓reduceDIte, stateAt,
                  Nat.lt_succ_self, decide_eq_false hgt, Int.cast_one, Int.cast_zero, add_zero,
                  one_mul]
                linarith
              · rw [satisfies_rawTransIneqToSym]
                simp only [Bool.false_eq_true, ↓reduceIte, CmpOp.holds_ge, List.sum_nil,
                  List.map_cons, List.map_nil, List.sum_cons, hr_lt, ↓reduceDIte, stateAt,
                  Nat.lt_succ_self, decide_eq_false hgt, Int.cast_neg, Int.cast_one, Int.cast_zero,
                  add_zero, zero_add, neg_mul, one_mul]
                linarith
              · simp only [frame, List.mem_flatMap, List.mem_filter, List.mem_range, bne_iff_ne,
                  List.mem_cons, List.not_mem_nil, or_false] at hf
                rcases hf with ⟨j, ⟨hj_lt, hj_ne⟩, rfl | rfl⟩ <;>
                · have hiff : (j < r) ↔ (j < r + 1) := by omega
                  rw [satisfies_rawTransIneqToSym]
                  simp only [Bool.false_eq_true, ↓reduceIte, CmpOp.holds_ge, List.sum_nil,
                    List.map_cons, List.map_nil, List.sum_cons, hj_lt, ↓reduceDIte, stateAt,
                    Int.cast_zero, Int.cast_neg, Int.cast_one, neg_mul, one_mul, add_zero, zero_add,
                    hiff]
                  linarith
    obtain ⟨π, hch, hint, hrel⟩ :=
      hsuf (φ.vars.length + 1) 0 (Nat.sub_zero _) (Nat.zero_le _)
    refine ⟨π, ?_, ?_⟩
    · rw [PTS.isBasicPath_iff, hcutset]
      refine ⟨by simp, by simp, hch, fun v hv hmem ↦ ?_⟩
      obtain ⟨hn0, hnk⟩ := hint v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hn0 rfl
      · exact hnk rfl
    · have h0 : stateAt 0 = tval := by ext j; simp [stateAt]
      have h1 : stateAt (φ.vars.length + 1) =
          fun j ↦ if decide (1 / 2 < tval j) then 1 else 0 := by
        ext j; simp [stateAt, show j.1 < φ.vars.length + 1 by omega]
      rwa [h0, h1] at hrel
  have hthetaf_iff : ∀ (tval : Fin φ.vars.length → ℝ) (b : Fin φ.vars.length → Bool),
      PolyDNF.eval (fun j ↦ if b j then 1 else 0)
        ((Γ.instantiate tval).inv (Fin.last (φ.vars.length + 1))) ↔
        ∀ c ∈ φ, ∃ l ∈ c,
          (if h : φ.vars.idxOf l.1 < φ.vars.length then b ⟨φ.vars.idxOf l.1, h⟩ else false) =
            l.2 := by
    intro tval b
    have hfl : Fin.last (φ.vars.length + 1) ≠ (0 : Fin (φ.vars.length + 2)) := by
      intro h; have := congrArg Fin.val h; simp [Fin.last] at this
    have hinvf : (Γ.instantiate tval).inv (Fin.last (φ.vars.length + 1)) =
        SymDNF.instantiate tval [(satSPTSData φ).thetaf.map rawStateIneqToSym] := by
      simp only [Γ, LinearSPTSData.toSPTS, SPTS.instantiate_inv, hl0_eq, hlf_eq, hfl, ↓reduceIte]
    rw [hinvf, eval_polyDNF_rawState]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun c hc ↦ ?_
    rw [satisfies_rawStateIneqToSym]
    simp only [↓reduceIte, CmpOp.holds_gt, List.map_nil, List.sum_nil, add_zero]
    have hvars : ∀ l ∈ c, l.1 ∈ φ.vars := fun l hl ↦
      CNF.mem_vars.2 ⟨c, hc, l.2, by simpa using hl⟩
    rw [eval_clause_ineq φ.vars rfl c hvars b]
    constructor
    · intro hpos
      have hcnt : 0 < c.countP fun l ↦
          (if h : φ.vars.idxOf l.1 < φ.vars.length then b ⟨φ.vars.idxOf l.1, h⟩ else false) ==
            l.2 := by
        by_contra h0
        have hzero : (c.countP fun l ↦
            (if h : φ.vars.idxOf l.1 < φ.vars.length then b ⟨φ.vars.idxOf l.1, h⟩ else false) ==
              l.2) = 0 := by omega
        rw [hzero] at hpos; norm_num at hpos
      obtain ⟨l, hl, hpred⟩ := List.countP_pos_iff.1 hcnt
      exact ⟨l, hl, by simpa using hpred⟩
    · rintro ⟨l, hl, hmatch⟩
      have hcnt : 1 ≤ c.countP fun l ↦
          (if h : φ.vars.idxOf l.1 < φ.vars.length then b ⟨φ.vars.idxOf l.1, h⟩ else false) ==
            l.2 :=
        Nat.succ_le_of_lt (List.countP_pos_iff.2 ⟨l, hl, by simp [hmatch]⟩)
      have hcntR : (1 : ℝ) ≤ (c.countP fun l ↦
          (if h : φ.vars.idxOf l.1 < φ.vars.length then b ⟨φ.vars.idxOf l.1, h⟩ else false) ==
            l.2 : ℕ) := by
        exact_mod_cast hcnt
      linarith
  rw [SPTS.isSolvable_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    let tval : Fin φ.vars.length → ℝ := fun j ↦ if σ (φ.vars[j.1]'j.2) then 1 else 0
    refine ⟨tval, ?_⟩
    rw [PTS.isInductivelyValid_iff]
    intro src dst π hbp v v' hsrc hrel
    rcases (PTS.isBasicPath_iff _ _ _ _).1 hbp with ⟨hsrc_c, hdst_c, hch, _⟩
    obtain ⟨hle_sd, _, hround⟩ := hchain_sem tval π src dst hch v v' hrel
    have hcut_cases : ∀ l : Fin (φ.vars.length + 2), l ∈ (Γ.instantiate tval).cutset →
        l = 0 ∨ l = Fin.last (φ.vars.length + 1) := by
      intro l hl; rw [hcutset] at hl
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hl
    rcases hcut_cases src hsrc_c with rfl | rfl <;>
      rcases hcut_cases dst hdst_c with rfl | rfl
    · cases π with
      | nil => rw [PTS.pathRel_nil] at hrel; subst hrel; exact hsrc
      | cons τ _ =>
        obtain ⟨hdst, _⟩ := htrans_step tval τ hch.1
        obtain ⟨h2, _, _⟩ := hchain_sem tval _ τ.dst 0 hch.2.2 _ _ hrel.choose_spec.2
        rw [hdst, hch.2.1] at h2; simp at h2
    · have hv_eq : v = tval := (htheta₀_iff tval v).1 hsrc
      subst hv_eq
      have hv'_eq : v' = fun j ↦ if decide (1 / 2 < tval j) then 1 else 0 := by
        ext j; exact hround j (Nat.zero_le _) (by simp [Fin.last])
      rw [hv'_eq, hthetaf_iff]
      intro c hc
      obtain ⟨l, hl, hsat⟩ := (Clause.eval_eq_true_iff σ c).1
        ((CNF.eval_eq_true_iff σ φ).1 hσ c hc)
      refine ⟨l, hl, ?_⟩
      have hl_mem : l.1 ∈ φ.vars := CNF.mem_vars.2 ⟨c, hc, l.2, by simpa using hl⟩
      have hidx : φ.vars.idxOf l.1 < φ.vars.length := List.idxOf_lt_length_iff.2 hl_mem
      simp only [hidx, ↓reduceDIte, tval, List.getElem_idxOf]
      cases hσl : σ l.1
      · simp only [Bool.false_eq_true, ↓reduceIte,
          decide_eq_false (show ¬ ((1 / 2 : ℝ) < 0) by norm_num)]
        exact hσl.symm.trans hsat
      · simp only [↓reduceIte, decide_eq_true (show (1 / 2 : ℝ) < 1 by norm_num)]
        exact hσl.symm.trans hsat
    · simp [Fin.last] at hle_sd
    · cases π with
      | nil => rw [PTS.pathRel_nil] at hrel; subst hrel; exact hsrc
      | cons τ _ =>
        obtain ⟨_, hle⟩ := htrans_step tval τ hch.1
        rw [hch.2.1] at hle; simp [Fin.last] at hle
  · rintro ⟨tval, hind⟩
    obtain ⟨π, hbp, hrel⟩ := hex_path tval
    have hpost := (PTS.isInductivelyValid_iff _).1 hind 0 (Fin.last (φ.vars.length + 1)) π hbp
      tval _ ((htheta₀_iff tval tval).2 rfl) hrel
    rw [hthetaf_iff] at hpost
    let σ : ℕ → Bool := fun v ↦
      if h : φ.vars.idxOf v < φ.vars.length then decide (1 / 2 < tval ⟨φ.vars.idxOf v, h⟩)
      else false
    refine ⟨σ, (CNF.eval_eq_true_iff σ φ).2 fun c hc ↦ (Clause.eval_eq_true_iff σ c).2 ?_⟩
    exact hpost c hc

/-- **Correctness of the §4.2 reduction (`main.tex:1036`)**:
`φ ∈ ThreeSAT ↔ threeSATToLinearSPTS φ ∈ LinearTBSP`. -/
theorem mem_ThreeSAT_iff_linearTBSP (φ : CNF ℕ) :
    φ ∈ ThreeSAT ↔ threeSATToLinearSPTS φ ∈ LinearTBSP := by
  by_cases h3 : φ.all (fun c ↦ decide (c.length ≤ 3)) = true
  · have hlen3 : ∀ c ∈ φ, c.length ≤ 3 := by
      simpa only [List.all_eq_true, decide_eq_true_eq] using h3
    have hd_eq : threeSATToLinearSPTS φ = satSPTSData φ := by
      simp [threeSATToLinearSPTS, threeSATToLinearSPTSTuple, satSPTSData, h3]
    rw [hd_eq]
    have hiff : satSPTSData φ ∈ LinearTBSP ↔
        ((satSPTSData φ).toSPTS (satSPTSData_hne φ)).IsSolvable :=
      ⟨fun ⟨_, hs⟩ ↦ hs, fun hs ↦ ⟨satSPTSData_hne φ, hs⟩⟩
    rw [hiff, ← satisfiable_iff_satSPTSData_solvable φ]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hlen3, h⟩⟩
  · have hnot3 : φ ∉ ThreeSAT := fun h ↦
      h3 (List.all_eq_true.2 fun c hc ↦ decide_eq_true (h.1 c hc))
    have hd_unsat : threeSATToLinearSPTS φ =
        ⟨0, 0, 1, 0, 1, [], [([-1], [], [], true)], [(0, 1, [])], [0, 1]⟩ := by
      simp [threeSATToLinearSPTS, threeSATToLinearSPTSTuple, unsatLinearSPTSTuple, h3]
    have hnotL : threeSATToLinearSPTS φ ∉ LinearTBSP := by
      rw [hd_unsat]
      rintro ⟨hne, hsolv⟩
      obtain ⟨tval, hind⟩ := (SPTS.isSolvable_iff _).1 hsolv
      let d₀ : LinearSPTSData :=
        ⟨0, 0, 1, 0, 1, [], [([-1], [], [], true)], [(0, 1, [])], [0, 1]⟩
      let τ₀ : PTSTransition 0 (Fin 2) := ⟨0, 1, [ [] ]⟩
      have hbp : (d₀.toSPTS hne).instantiate tval |>.IsBasicPath 0 1 [τ₀] := by
        rw [PTS.isBasicPath_iff]
        refine ⟨by simp [d₀, LinearSPTSData.toSPTS],
          by simp [d₀, LinearSPTSData.toSPTS],
          ⟨by
            rw [SPTS.instantiate_transitions, List.mem_map]
            exact ⟨⟨0, 1, [ [] ]⟩, by simp [d₀, LinearSPTSData.toSPTS],
              by ext <;> simp [τ₀]⟩, rfl, rfl⟩,
          by simp⟩
      have hpost := (PTS.isInductivelyValid_iff _).1 hind 0 1 [τ₀] hbp Fin.elim0 Fin.elim0
        (by simp [LinearSPTSData.toSPTS])
        ⟨Fin.elim0, by simp [τ₀], rfl⟩
      have hne01 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
      have h0 : (⟨0 % (1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin 2) = 0 := rfl
      have h1 : (⟨1 % (1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin 2) = 1 := rfl
      have hinv1 : ((d₀.toSPTS hne).instantiate tval).inv 1 =
          SymDNF.instantiate tval [[rawStateIneqToSym ([-1], [], [], true)]] := by
        simp only [d₀, LinearSPTSData.toSPTS, SPTS.instantiate_inv, h0, h1, hne01, ↓reduceIte,
          List.map_cons, List.map_nil]
      rw [hinv1] at hpost
      have hsat : ((rawStateIneqToSym (n := 0) (m := 0) ([-1], [], [], true)).instantiate
          tval).Satisfies Fin.elim0 :=
        (eval_polyDNF_rawState tval Fin.elim0 [([-1], [], [], true)]).1 hpost _
          (List.mem_cons_self ..)
      rw [satisfies_rawStateIneqToSym] at hsat
      simp only [↓reduceIte, CmpOp.holds_gt, List.sum_cons, List.sum_nil, List.map_nil,
        Int.cast_neg, Int.cast_one, add_zero] at hsat
      linarith
    exact ⟨fun h ↦ False.elim (hnot3 h), fun h ↦ False.elim (hnotL h)⟩

private theorem computableInPolyTime_singleton {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {f : γ → α} (hf : ComputableInPolyTime f encIn encA) :
    ComputableInPolyTime (fun x ↦ [f x]) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp (hf.prod (ComputableInPolyTime.const []))

private theorem computableInPolyTime_pairList {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {f g : γ → α}
    (hf : ComputableInPolyTime f encIn encA) (hg : ComputableInPolyTime g encIn encA) :
    ComputableInPolyTime (fun x ↦ [f x, g x]) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp (hf.prod (computableInPolyTime_singleton hg))

private theorem computableInPolyTime_eqFramePair :
    ComputableInPolyTime
      (fun j : ℕ ↦ ([([], [(j, -1)], [(j, 1)], [], false),
        ([], [(j, 1)], [(j, -1)], [], false)] : List RawTransIneq))
      encUnary (encList encRawTransIneq) := by
  have hid : ComputableInPolyTime (fun j : ℕ ↦ j) encUnary encUnary :=
    ComputableInPolyTime.id'
  have h1 : ComputableInPolyTime
      (fun j : ℕ ↦ (([], [(j, -1)], [(j, 1)], [], false) : RawTransIneq))
      encUnary encRawTransIneq :=
    (ComputableInPolyTime.const ([] : List ℤ)).prod
      ((computableInPolyTime_singleton (hid.prod (ComputableInPolyTime.const (-1 : ℤ)))).prod
        ((computableInPolyTime_singleton (hid.prod (ComputableInPolyTime.const (1 : ℤ)))).prod
          ((ComputableInPolyTime.const ([] : List (ℕ × ℤ))).prod
            (ComputableInPolyTime.const false))))
  have h2 : ComputableInPolyTime
      (fun j : ℕ ↦ (([], [(j, 1)], [(j, -1)], [], false) : RawTransIneq))
      encUnary encRawTransIneq :=
    (ComputableInPolyTime.const ([] : List ℤ)).prod
      ((computableInPolyTime_singleton (hid.prod (ComputableInPolyTime.const (1 : ℤ)))).prod
        ((computableInPolyTime_singleton (hid.prod (ComputableInPolyTime.const (-1 : ℤ)))).prod
          ((ComputableInPolyTime.const ([] : List (ℕ × ℤ))).prod
            (ComputableInPolyTime.const false))))
  exact computableInPolyTime_pairList h1 h2

/-- Polynomial-time computability of the §4.2 `branchPairTrans` helper under unary encodings. -/
private theorem computableInPolyTime_branchPairTrans :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ branchPairTrans p.1 p.2)
      (encPair encUnary encUnary) (encList encRawLinearTrans) := by
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.fst encUnary encUnary
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd encUnary encUnary
  have h2succ : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2 + 1)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add' h2 (ComputableInPolyTime.const 1)
  have hrange : ComputableInPolyTime (fun p : ℕ × ℕ ↦ List.range p.1)
      (encPair encUnary encUnary) (encList encUnary) :=
    ComputableInPolyTime.unary_range' h1
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range p.1).filter (fun j ↦ j != p.2))
      (encPair encUnary encUnary) (encList encUnary) := by
    have htest : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.2 != q.1.2)
        (encPair (encPair encUnary encUnary) encUnary) encBool := by
      have hbeq : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.2 == q.1.2)
          (encPair (encPair encUnary encUnary) encUnary) encBool :=
        ComputableInPolyTime.unary_beq
          (ComputableInPolyTime.snd _ _)
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hbne : (fun q : (ℕ × ℕ) × ℕ ↦ q.2 != q.1.2) =
          fun q ↦ if q.2 == q.1.2 then false else true := by
        funext q; simp only [bne]; cases q.2 == q.1.2 <;> rfl
      rw [hbne]
      exact ComputableInPolyTime.ite hbeq (ComputableInPolyTime.const false)
        (ComputableInPolyTime.const true)
    exact ComputableInPolyTime.filterWithInput hrange htest
  have hframe : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        ((List.range p.1).filter (fun j ↦ j != p.2)).flatMap fun j ↦
          ([([], [(j, -1)], [(j, 1)], [], false), ([], [(j, 1)], [(j, -1)], [], false)] :
            List RawTransIneq))
      (encPair encUnary encUnary) (encList encRawTransIneq) :=
    ComputableInPolyTime.flatMapWithInput hfilt
      (computableInPolyTime_eqFramePair.comp (ComputableInPolyTime.snd _ _))
  have mkPre (c : List ℤ) (k : ℤ) (strict : Bool) :
      ComputableInPolyTime (fun p : ℕ × ℕ ↦ ((c, [(p.2, k)], [], [], strict) : RawTransIneq))
        (encPair encUnary encUnary) encRawTransIneq :=
    (ComputableInPolyTime.const c).prod
      ((computableInPolyTime_singleton (h2.prod (ComputableInPolyTime.const k))).prod
        ((ComputableInPolyTime.const ([] : List (ℕ × ℤ))).prod
          ((ComputableInPolyTime.const ([] : List (ℕ × ℤ))).prod
            (ComputableInPolyTime.const strict))))
  have mkPost (c : List ℤ) (k : ℤ) :
      ComputableInPolyTime (fun p : ℕ × ℕ ↦ ((c, [], [(p.2, k)], [], false) : RawTransIneq))
        (encPair encUnary encUnary) encRawTransIneq :=
    (ComputableInPolyTime.const c).prod
      ((ComputableInPolyTime.const ([] : List (ℕ × ℤ))).prod
        ((computableInPolyTime_singleton (h2.prod (ComputableInPolyTime.const k))).prod
          ((ComputableInPolyTime.const ([] : List (ℕ × ℤ))).prod
            (ComputableInPolyTime.const false))))
  have hthenIneqs : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        ([(-1 : ℤ)], [(p.2, 2)], [], [], true) ::
        ([(-1 : ℤ)], [], [(p.2, 1)], [], false) ::
        ([(1 : ℤ)], [], [(p.2, -1)], [], false) ::
        ((List.range p.1).filter (fun j ↦ j != p.2)).flatMap fun j ↦
          ([([], [(j, -1)], [(j, 1)], [], false), ([], [(j, 1)], [(j, -1)], [], false)] :
            List RawTransIneq))
      (encPair encUnary encUnary) (encList encRawTransIneq) :=
    (ComputableInPolyTime.cons encRawTransIneq).comp ((mkPre [-1] 2 true).prod
      ((ComputableInPolyTime.cons encRawTransIneq).comp ((mkPost [-1] 1).prod
        ((ComputableInPolyTime.cons encRawTransIneq).comp ((mkPost [1] (-1)).prod hframe)))))
  have helseIneqs : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        ([(1 : ℤ)], [(p.2, -2)], [], [], false) ::
        ([], [], [(p.2, 1)], [], false) ::
        ([], [], [(p.2, -1)], [], false) ::
        ((List.range p.1).filter (fun j ↦ j != p.2)).flatMap fun j ↦
          ([([], [(j, -1)], [(j, 1)], [], false), ([], [(j, 1)], [(j, -1)], [], false)] :
            List RawTransIneq))
      (encPair encUnary encUnary) (encList encRawTransIneq) :=
    (ComputableInPolyTime.cons encRawTransIneq).comp ((mkPre [1] (-2) false).prod
      ((ComputableInPolyTime.cons encRawTransIneq).comp ((mkPost [] 1).prod
        ((ComputableInPolyTime.cons encRawTransIneq).comp ((mkPost [] (-1)).prod hframe)))))
  exact computableInPolyTime_pairList
    (h2.prod (h2succ.prod hthenIneqs))
    (h2.prod (h2succ.prod helseIneqs))

/-- **Polynomial-time computability of `threeSATToLinearSPTS` under unary integer/index encoding
(`encLinearSPTS`)**: establishing Strong NP-hardness (`main.tex:1017-1036`). -/
theorem computableInPolyTime_threeSATToLinearSPTS :
    ComputableInPolyTime threeSATToLinearSPTS encCNF encLinearSPTS := by
  have htup : ComputableInPolyTime threeSATToLinearSPTSTuple encCNF encLinearSPTSTuple := by
    have hguard : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.all fun c ↦ decide (c.length ≤ 3))
        encCNF encBool := computableInPolyTime_all_length_le 3
    have hk : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.vars.length) encCNF encUnary :=
      SAT.computableInPolyTime_vars_length (by fun_prop)
    have hk1 : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.vars.length + 1) encCNF encUnary :=
      ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 1)
    have hrange : ComputableInPolyTime (fun φ : CNF ℕ ↦ List.range φ.vars.length)
        encCNF (encList encUnary) := ComputableInPolyTime.unary_range' hk
    have htheta₀ : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ (List.range φ.vars.length).flatMap fun i ↦
          ([([], [(i, 1)], [(i, -1)], false), ([], [(i, -1)], [(i, 1)], false)] :
            List RawStateIneq))
        encCNF (encList encRawStateIneq) := by
      have hi : ComputableInPolyTime (fun q : CNF ℕ × ℕ ↦ q.2)
          (encPair encCNF encUnary) encUnary := ComputableInPolyTime.snd _ _
      have ha : ComputableInPolyTime
          (fun q : CNF ℕ × ℕ ↦ (([], [(q.2, 1)], [(q.2, -1)], false) : RawStateIneq))
          (encPair encCNF encUnary) encRawStateIneq :=
        (ComputableInPolyTime.const ([] : List ℤ)).prod
          ((computableInPolyTime_singleton (hi.prod (ComputableInPolyTime.const (1 : ℤ)))).prod
            ((computableInPolyTime_singleton (hi.prod (ComputableInPolyTime.const (-1 : ℤ)))).prod
              (ComputableInPolyTime.const false)))
      have hb : ComputableInPolyTime
          (fun q : CNF ℕ × ℕ ↦ (([], [(q.2, -1)], [(q.2, 1)], false) : RawStateIneq))
          (encPair encCNF encUnary) encRawStateIneq :=
        (ComputableInPolyTime.const ([] : List ℤ)).prod
          ((computableInPolyTime_singleton (hi.prod (ComputableInPolyTime.const (-1 : ℤ)))).prod
            ((computableInPolyTime_singleton (hi.prod (ComputableInPolyTime.const (1 : ℤ)))).prod
              (ComputableInPolyTime.const false)))
      exact ComputableInPolyTime.flatMapWithInput hrange (computableInPolyTime_pairList ha hb)
    have hthetaf : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ φ.map fun c ↦
          (((-1 : ℤ) :: c.map (fun l ↦ if l.2 then (0 : ℤ) else 2),
            c.map (fun l ↦ (φ.vars.idxOf l.1, if l.2 then (2 : ℤ) else -2)),
            [], true) : RawStateIneq))
        encCNF (encList encRawStateIneq) := by
      have hidx : ComputableInPolyTime (fun p : (CNF ℕ × Clause ℕ) × Literal ℕ ↦
          p.1.1.vars.idxOf p.2.1)
          (encPair (encPair encCNF (encList (encPair encNat encBool))) (encPair encNat encBool))
          encUnary :=
        ComputableInPolyTime.idxOfWithInput (by fun_prop) (by fun_prop)
      have hlit_term : ComputableInPolyTime
          (fun p : (CNF ℕ × Clause ℕ) × Literal ℕ ↦
            (p.1.1.vars.idxOf p.2.1, if p.2.2 then (2 : ℤ) else -2))
          (encPair (encPair encCNF (encList (encPair encNat encBool))) (encPair encNat encBool))
          (encPair encUnary encIntUnary) :=
        hidx.prod (ComputableInPolyTime.ite (by fun_prop) (ComputableInPolyTime.const (2 : ℤ))
          (ComputableInPolyTime.const (-2 : ℤ)))
      have hconst_term : ComputableInPolyTime
          (fun p : (CNF ℕ × Clause ℕ) × Literal ℕ ↦ if p.2.2 then (0 : ℤ) else 2)
          (encPair (encPair encCNF (encList (encPair encNat encBool))) (encPair encNat encBool))
          encIntUnary :=
        ComputableInPolyTime.ite (by fun_prop) (ComputableInPolyTime.const (0 : ℤ))
          (ComputableInPolyTime.const (2 : ℤ))
      have hclause : ComputableInPolyTime
          (fun p : CNF ℕ × Clause ℕ ↦
            (((-1 : ℤ) :: p.2.map (fun l ↦ if l.2 then (0 : ℤ) else 2),
              p.2.map (fun l ↦ (p.1.vars.idxOf l.1, if l.2 then (2 : ℤ) else -2)),
              ([] : List (ℕ × ℤ)), true) : RawStateIneq))
          (encPair encCNF (encList (encPair encNat encBool))) encRawStateIneq := by
        have hconsts : ComputableInPolyTime
            (fun p : CNF ℕ × Clause ℕ ↦
              (-1 : ℤ) :: p.2.map (fun l ↦ if l.2 then (0 : ℤ) else 2))
            (encPair encCNF (encList (encPair encNat encBool))) (encList encIntUnary) :=
          (ComputableInPolyTime.cons encIntUnary).comp
            ((ComputableInPolyTime.const (-1 : ℤ)).prod
              (ComputableInPolyTime.mapWith hconst_term ComputableInPolyTime.id'
                (ComputableInPolyTime.snd _ _)))
        have hterms : ComputableInPolyTime
            (fun p : CNF ℕ × Clause ℕ ↦
              p.2.map (fun l ↦ (p.1.vars.idxOf l.1, if l.2 then (2 : ℤ) else -2)))
            (encPair encCNF (encList (encPair encNat encBool)))
            (encList (encPair encUnary encIntUnary)) :=
          ComputableInPolyTime.mapWith hlit_term ComputableInPolyTime.id'
            (ComputableInPolyTime.snd _ _)
        exact hconsts.prod (hterms.prod
          ((ComputableInPolyTime.const ([] : List (ℕ × ℤ))).prod
            (ComputableInPolyTime.const true)))
      exact ComputableInPolyTime.mapWith hclause ComputableInPolyTime.id' ComputableInPolyTime.id'
    have htrans : ComputableInPolyTime
        (fun φ : CNF ℕ ↦
          (List.range φ.vars.length).flatMap (branchPairTrans φ.vars.length) ++
            [(φ.vars.length, φ.vars.length + 1,
              (List.range φ.vars.length).flatMap fun j ↦
                ([([], [(j, -1)], [(j, 1)], [], false),
                  ([], [(j, 1)], [(j, -1)], [], false)] : List RawTransIneq))])
        encCNF (encList encRawLinearTrans) := by
      have hbranches : ComputableInPolyTime
          (fun φ : CNF ℕ ↦ (List.range φ.vars.length).flatMap (branchPairTrans φ.vars.length))
          encCNF (encList encRawLinearTrans) :=
        ComputableInPolyTime.flatMapWith computableInPolyTime_branchPairTrans hk hrange
      have hid_ineqs : ComputableInPolyTime
          (fun φ : CNF ℕ ↦ (List.range φ.vars.length).flatMap fun j ↦
            ([([], [(j, -1)], [(j, 1)], [], false),
              ([], [(j, 1)], [(j, -1)], [], false)] : List RawTransIneq))
          encCNF (encList encRawTransIneq) :=
        ComputableInPolyTime.flatMapWithInput hrange
          (computableInPolyTime_eqFramePair.comp (ComputableInPolyTime.snd _ _))
      have hid_list : ComputableInPolyTime
          (fun φ : CNF ℕ ↦ [(φ.vars.length, φ.vars.length + 1,
              (List.range φ.vars.length).flatMap fun j ↦
                ([([], [(j, -1)], [(j, 1)], [], false),
                  ([], [(j, 1)], [(j, -1)], [], false)] : List RawTransIneq))])
          encCNF (encList encRawLinearTrans) :=
        computableInPolyTime_singleton (hk.prod (hk1.prod hid_ineqs))
      exact (ComputableInPolyTime.listAppend encRawLinearTrans).comp (hbranches.prod hid_list)
    have hcut : ComputableInPolyTime (fun φ : CNF ℕ ↦ [0, φ.vars.length + 1])
        encCNF (encList encUnary) :=
      computableInPolyTime_pairList (ComputableInPolyTime.const 0) hk1
    have hmain : ComputableInPolyTime
        (fun φ : CNF ℕ ↦
          (φ.vars.length, φ.vars.length, φ.vars.length + 1, 0, φ.vars.length + 1,
            (List.range φ.vars.length).flatMap (fun i ↦
              ([([], [(i, 1)], [(i, -1)], false), ([], [(i, -1)], [(i, 1)], false)] :
                List RawStateIneq)),
            φ.map (fun c ↦
              (((-1 : ℤ) :: c.map (fun l ↦ if l.2 then (0 : ℤ) else 2),
                c.map (fun l ↦ (φ.vars.idxOf l.1, if l.2 then (2 : ℤ) else -2)),
                [], true) : RawStateIneq)),
            (List.range φ.vars.length).flatMap (branchPairTrans φ.vars.length) ++
              [(φ.vars.length, φ.vars.length + 1,
                (List.range φ.vars.length).flatMap fun j ↦
                  ([([], [(j, -1)], [(j, 1)], [], false),
                    ([], [(j, 1)], [(j, -1)], [], false)] : List RawTransIneq))],
            [0, φ.vars.length + 1]))
        encCNF encLinearSPTSTuple :=
      hk.prod (hk.prod (hk1.prod ((ComputableInPolyTime.const 0).prod
        (hk1.prod (htheta₀.prod (hthetaf.prod (htrans.prod hcut)))))))
    exact ComputableInPolyTime.ite hguard hmain (ComputableInPolyTime.const unsatLinearSPTSTuple)
  exact htup.of_enc_eq fun _ ↦ rfl

/-- Polynomial-time many-one reduction from `ThreeSAT` to unary-encoded `LinearTBSP`
(`main.tex:1017-1036`). -/
theorem polyTimeReducible_ThreeSAT_LinearTBSP :
    PolyTimeReducible encCNF encLinearSPTS ThreeSAT LinearTBSP :=
  ⟨threeSATToLinearSPTS, computableInPolyTime_threeSATToLinearSPTS, mem_ThreeSAT_iff_linearTBSP⟩

/-- **Strong NP-hardness of Linear/Affine TBSP (`main.tex:1017-1036`)**:
`LinearTBSP` is `NP`-hard even when all integer coefficients, variable counts, and location
indices are encoded in **unary** (`encLinearSPTS`). -/
theorem linearTBSP_npHard : NPHard encLinearSPTS LinearTBSP :=
  ThreeSAT_npHard.trans polyTimeReducible_ThreeSAT_LinearTBSP

end Reduction

end

end Papers.arxiv_2209_03602
