module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.XP
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Normalized Weighted Satisfiability and `W[SAT]`

This module defines the weighted normalized Boolean satisfiability problems used throughout
`arXiv:2208.12543` (Section 2, Section 3, Appendix A, Appendix B):

* `NormFormula t` and `WeightedNormSAT t`: weighted `t`-normalized satisfiability (`⋀ ⋁ ⋀ …` of
  `t` alternating layers over literals).
* `PureNormFormula t`, `WeightedAntiMonotoneNormSAT t`, and `WeightedMonotoneNormSAT t`: the
  anti-monotone (all literals negative) and monotone (all literals positive) restrictions.
* `WeightedNormSAT_mem_W`, `WeightedAntiMonotoneNormSAT_mem_W`, `WeightedMonotoneNormSAT_mem_W`:
  membership in `Cslib.Complexity.W t` for all `t`.
* `FormulaNode`, `WeightedFormulaSAT`, `WeightedAntiMonotoneSAT`, `WSAT`, `WSATHard`:
  unbounded-depth Boolean formulas (trees of `∧`, `∨`, `¬`, and variables) and the class `W[SAT]`.
-/

namespace Papers.arxiv_2208_12543

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### `t`-normalized Boolean formulas -/

/-- A `t`-normalized Boolean formula: `0`-level is a literal `(var, pos)` (`pos = true` for `x_v`,
`pos = false` for `¬x_v`), and level `t + 1` is a list of level-`t` subformulas. -/
abbrev NormFormula : ℕ → Type
  | 0 => ℕ × Bool
  | t + 1 => List (NormFormula t)

/-- Binary encoding of `NormFormula t` (variables in binary). -/
@[expose] def encNormFormula : (t : ℕ) → NormFormula t ↪ List Bool
  | 0 => encPair encNat encBool
  | t + 1 => encList (encNormFormula t)

/-- Evaluate a `t`-normalized formula under assignment `α : ℕ → Bool`, where `topAnd = true`
interprets the top layer as a conjunction `⋀` and `topAnd = false` as a disjunction `⋁`. -/
@[expose] def evalNorm (topAnd : Bool) : {t : ℕ} → NormFormula t → (ℕ → Bool) → Bool
  | 0, (v, pos), α => if pos then α v else !(α v)
  | _ + 1, fs, α =>
    if topAnd then fs.all (fun f => evalNorm false f α)
    else fs.any (fun f => evalNorm true f α)

theorem evalNorm_zero (topAnd : Bool) (v : ℕ) (pos : Bool) (α : ℕ → Bool) :
    evalNorm topAnd (t := 0) (v, pos) α = (if pos then α v else !(α v)) := rfl

theorem evalNorm_succ (topAnd : Bool) {t : ℕ} (fs : NormFormula (t + 1)) (α : ℕ → Bool) :
    evalNorm topAnd (t := t + 1) fs α =
      (if topAnd then fs.all (fun f => evalNorm false f α)
       else fs.any (fun f => evalNorm true f α)) := rfl

/-- Bitstring assignment function `ℕ → Bool` extending `x : BitString n` by `false` outside `n`. -/
@[expose] def bitAssign {n : ℕ} (x : Cslib.BitString n) (v : ℕ) : Bool :=
  if h : v < n then x ⟨v, h⟩ else false

theorem bitAssign_eq {n : ℕ} (x : Cslib.BitString n) (v : ℕ) :
    bitAssign x v = (if h : v < n then x ⟨v, h⟩ else false) := rfl

/-- An instance of **Weighted `t`-Normalized Satisfiability**: number of variables `numVars`
(encoded in unary, matching `WCSInstance`), a `t`-normalized formula `formula`, and target Hamming
weight `weight`. -/
structure NormSATInstance (t : ℕ) where
  /-- Number of variables `n`. -/
  numVars : ℕ
  /-- The `t`-normalized formula (top layer conjunction `⋀`). -/
  formula : NormFormula t
  /-- Target Hamming weight `k`. -/
  weight : ℕ

/-- Binary encoding of `NormSATInstance t`. -/
@[expose] def encNormSAT (t : ℕ) : NormSATInstance t ↪ List Bool :=
  ⟨fun I => encPair encUnary (encPair (encNormFormula t) encNat) (I.numVars, (I.formula, I.weight)),
    fun I₁ I₂ h => by
      have h' := (encPair encUnary (encPair (encNormFormula t) encNat)).injective h
      cases I₁; cases I₂
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      rfl⟩

/-- **Weighted `t`-Normalized Satisfiability**: instances satisfied by a weight-`k` assignment. -/
@[expose] def WeightedNormSAT (t : ℕ) : Set (NormSATInstance t) :=
  {I | ∃ x : Cslib.BitString I.numVars,
    Cslib.BitString.weight x = I.weight ∧ evalNorm true I.formula (bitAssign x) = true}

theorem WeightedNormSAT_eq (t : ℕ) :
    WeightedNormSAT t = (
  {I | ∃ x : Cslib.BitString I.numVars,
    Cslib.BitString.weight x = I.weight ∧ evalNorm true I.formula (bitAssign x) = true}
    ) := rfl

/-- A pure (all-positive or all-negative) `t`-normalized formula: leaves are variable indices. -/
abbrev PureNormFormula : ℕ → Type
  | 0 => ℕ
  | t + 1 => List (PureNormFormula t)

/-- Binary encoding of `PureNormFormula t`. -/
@[expose] def encPureNormFormula : (t : ℕ) → PureNormFormula t ↪ List Bool
  | 0 => encNat
  | t + 1 => encList (encPureNormFormula t)

/-- Embed a pure `t`-normalized formula into `NormFormula t` with uniform literal polarity `pos`. -/
@[expose] def PureNormFormula.toNorm (pos : Bool) : {t : ℕ} → PureNormFormula t → NormFormula t
  | 0, v => (v, pos)
  | _ + 1, fs => fs.map (PureNormFormula.toNorm pos)

/-- Evaluate a pure `t`-normalized formula with top connective `topAnd` and literal polarity `pos`
(`pos = false` for anti-monotone, `pos = true` for monotone). -/
@[expose] def evalPureNorm (topAnd pos : Bool) :
    {t : ℕ} → PureNormFormula t → (ℕ → Bool) → Bool
  | 0, v, α => if pos then α v else !(α v)
  | _ + 1, fs, α =>
    if topAnd then fs.all (fun f => evalPureNorm false pos f α)
    else fs.any (fun f => evalPureNorm true pos f α)

theorem evalPureNorm_zero (topAnd pos : Bool) (v : ℕ) (α : ℕ → Bool) :
    evalPureNorm topAnd pos (t := 0) v α = (if pos then α v else !(α v)) := rfl

theorem evalPureNorm_succ (topAnd pos : Bool) {t : ℕ} (fs : PureNormFormula (t + 1))
    (α : ℕ → Bool) :
    evalPureNorm topAnd pos (t := t + 1) fs α =
      (if topAnd then fs.all (fun f => evalPureNorm false pos f α)
       else fs.any (fun f => evalPureNorm true pos f α)) := rfl

theorem evalNorm_toNorm (topAnd pos : Bool) :
    ∀ {t : ℕ} (f : PureNormFormula t) (α : ℕ → Bool),
      evalNorm topAnd (f.toNorm pos) α = evalPureNorm topAnd pos f α
  | 0, _, _ => rfl
  | _ + 1, fs, α => by
    cases topAnd
    · simp only [evalNorm, evalPureNorm, PureNormFormula.toNorm, Bool.false_eq_true, ↓reduceIte,
        List.any_map]
      congr 1; funext f; exact evalNorm_toNorm true pos f α
    · simp only [evalNorm, evalPureNorm, PureNormFormula.toNorm, ↓reduceIte, List.all_map]
      congr 1; funext f; exact evalNorm_toNorm false pos f α

/-- An instance of pure (anti-monotone or monotone) weighted `t`-normalized satisfiability. -/
structure PureNormSATInstance (t : ℕ) where
  /-- Number of variables `n`. -/
  numVars : ℕ
  /-- The pure `t`-normalized formula. -/
  formula : PureNormFormula t
  /-- Target Hamming weight `k`. -/
  weight : ℕ

/-- Binary encoding of `PureNormSATInstance t`. -/
@[expose] def encPureNormSAT (t : ℕ) : PureNormSATInstance t ↪ List Bool :=
  ⟨fun I => encPair encUnary (encPair (encPureNormFormula t) encNat)
      (I.numVars, (I.formula, I.weight)),
    fun I₁ I₂ h => by
      have h' := (encPair encUnary (encPair (encPureNormFormula t) encNat)).injective h
      cases I₁; cases I₂
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      rfl⟩

/-- **Weighted Anti-Monotone `t`-Normalized Satisfiability** (`arXiv:2208.12543` Theorem 2). -/
@[expose] def WeightedAntiMonotoneNormSAT (t : ℕ) : Set (PureNormSATInstance t) :=
  {I | ∃ x : Cslib.BitString I.numVars,
    Cslib.BitString.weight x = I.weight ∧ evalPureNorm true false I.formula (bitAssign x) = true}

theorem WeightedAntiMonotoneNormSAT_eq (t : ℕ) :
    WeightedAntiMonotoneNormSAT t = (
  {I | ∃ x : Cslib.BitString I.numVars,
    Cslib.BitString.weight x = I.weight ∧ evalPureNorm true false I.formula (bitAssign x) = true}
    ) := rfl

/-- **Weighted Monotone `t`-Normalized Satisfiability** (`arXiv:2208.12543` Theorem 19). -/
@[expose] def WeightedMonotoneNormSAT (t : ℕ) : Set (PureNormSATInstance t) :=
  {I | ∃ x : Cslib.BitString I.numVars,
    Cslib.BitString.weight x = I.weight ∧ evalPureNorm true true I.formula (bitAssign x) = true}

theorem WeightedMonotoneNormSAT_eq (t : ℕ) :
    WeightedMonotoneNormSAT t = (
  {I | ∃ x : Cslib.BitString I.numVars,
    Cslib.BitString.weight x = I.weight ∧ evalPureNorm true true I.formula (bitAssign x) = true}
    ) := rfl

/-! ### Polytime projections and constructors for `NormSATInstance` and `PureNormSATInstance` -/

theorem computableInPolyTime_normSAT_numVars (t : ℕ) :
    ComputableInPolyTime (NormSATInstance.numVars (t := t)) (encNormSAT t) encUnary :=
  (ComputableInDegree.fst' (ComputableInDegree.of_eq
    (f := fun I : NormSATInstance t => (I.numVars, (I.formula, I.weight)))
    (fun _ => rfl))).computableInPolyTime

theorem computableInPolyTime_normSAT_formula (t : ℕ) :
    ComputableInPolyTime (NormSATInstance.formula (t := t)) (encNormSAT t) (encNormFormula t) :=
  (ComputableInDegree.fst' (ComputableInDegree.snd' (ComputableInDegree.of_eq
    (f := fun I : NormSATInstance t => (I.numVars, (I.formula, I.weight)))
    (fun _ => rfl)))).computableInPolyTime

theorem computableInPolyTime_normSAT_weight (t : ℕ) :
    ComputableInPolyTime (NormSATInstance.weight (t := t)) (encNormSAT t) encNat :=
  (ComputableInDegree.snd' (ComputableInDegree.snd' (ComputableInDegree.of_eq
    (f := fun I : NormSATInstance t => (I.numVars, (I.formula, I.weight)))
    (fun _ => rfl)))).computableInPolyTime

theorem computableInPolyTime_normSAT_mk {t : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {f : γ → NormFormula t} {k : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hf : ComputableInPolyTime f encIn (encNormFormula t))
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun a => (⟨n a, f a, k a⟩ : NormSATInstance t))
      encIn (encNormSAT t) :=
  (hn.prod (hf.prod hk)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_pureNormSAT_numVars (t : ℕ) :
    ComputableInPolyTime (PureNormSATInstance.numVars (t := t)) (encPureNormSAT t) encUnary :=
  (ComputableInDegree.fst' (ComputableInDegree.of_eq
    (f := fun I : PureNormSATInstance t => (I.numVars, (I.formula, I.weight)))
    (fun _ => rfl))).computableInPolyTime

theorem computableInPolyTime_pureNormSAT_formula (t : ℕ) :
    ComputableInPolyTime (PureNormSATInstance.formula (t := t))
      (encPureNormSAT t) (encPureNormFormula t) :=
  (ComputableInDegree.fst' (ComputableInDegree.snd' (ComputableInDegree.of_eq
    (f := fun I : PureNormSATInstance t => (I.numVars, (I.formula, I.weight)))
    (fun _ => rfl)))).computableInPolyTime

theorem computableInPolyTime_pureNormSAT_weight (t : ℕ) :
    ComputableInPolyTime (PureNormSATInstance.weight (t := t)) (encPureNormSAT t) encNat :=
  (ComputableInDegree.snd' (ComputableInDegree.snd' (ComputableInDegree.of_eq
    (f := fun I : PureNormSATInstance t => (I.numVars, (I.formula, I.weight)))
    (fun _ => rfl)))).computableInPolyTime

theorem computableInPolyTime_pureNormSAT_mk {t : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {f : γ → PureNormFormula t} {k : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hf : ComputableInPolyTime f encIn (encPureNormFormula t))
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun a => (⟨n a, f a, k a⟩ : PureNormSATInstance t))
      encIn (encPureNormSAT t) :=
  (hn.prod (hf.prod hk)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_pureToNorm (pos : Bool) :
    ∀ (t : ℕ), ComputableInPolyTime (PureNormFormula.toNorm pos (t := t))
      (encPureNormFormula t) (encNormFormula t)
  | 0 => by
    change ComputableInPolyTime (fun v : ℕ => (v, pos)) encNat (encPair encNat encBool)
    fun_prop
  | t + 1 => by
    have ih := computableInPolyTime_pureToNorm pos t
    change ComputableInPolyTime (fun fs : List (PureNormFormula t) =>
      fs.map (PureNormFormula.toNorm pos))
      (encList (encPureNormFormula t)) (encList (encNormFormula t))
    exact ComputableInPolyTime.mapWithInput .id'
      (ih.comp (ComputableInPolyTime.snd _ _))

/-! ### Membership of `WeightedNormSAT t` in `W[t]` -/

/-- Layer 0 of the compiled circuit: negations of inputs `0 .. n-1`, constant `false` at `2n`,
constant `true` at `2n + 1`. -/
@[expose] def normBaseGates (n : ℕ) : List (Unbounded.Op × List ℕ) :=
  (List.range n).map (fun i => (Unbounded.Op.not, [i])) ++
    [(Unbounded.Op.or 0, []), (Unbounded.Op.and 0, [])]

/-- Wire index for literal `(v, pos)` after `normBaseGates n`. -/
@[expose] def litWire (n : ℕ) (lit : ℕ × Bool) : ℕ :=
  if lit.1 < n then (if lit.2 then lit.1 else n + lit.1)
  else (if lit.2 then 2 * n else 2 * n + 1)

/-- Partition a flat list `xs` into consecutive slices whose lengths are given by `ls`. -/
@[expose] def splitByLengths {α : Type} : List ℕ → List α → List (List α)
  | [], _ => []
  | k :: ks, xs => xs.take k :: splitByLengths ks (xs.drop k)

private theorem splitByLengths_flatMap {α β : Type} (f : α → List β) :
    ∀ (as : List α), splitByLengths (as.map (fun a => (f a).length)) (as.flatMap f) = as.map f
  | [] => rfl
  | a :: as => by
    simp only [List.map_cons, List.flatMap_cons, splitByLengths]
    have h1 : (f a ++ as.flatMap f).take (f a).length = f a := by simp
    have h2 : (f a ++ as.flatMap f).drop (f a).length = as.flatMap f := by simp
    rw [h1, h2, splitByLengths_flatMap f as]

private theorem splitByLengths_map {α β : Type} (g : α → β) :
    ∀ (ls : List ℕ) (xs : List α),
      splitByLengths ls (xs.map g) = (splitByLengths ls xs).map (List.map g)
  | [], _ => rfl
  | k :: ks, xs => by
    simp only [splitByLengths, List.map_cons, ← List.map_take, ← List.map_drop]
    congr 1
    exact splitByLengths_map g ks (xs.drop k)

private theorem length_splitByLengths {α : Type} :
    ∀ (ls : List ℕ) (xs : List α), (splitByLengths ls xs).length = ls.length
  | [], _ => rfl
  | _ :: ks, xs => by simp [splitByLengths, length_splitByLengths ks]

private theorem mem_of_mem_splitByLengths {α : Type} :
    ∀ (ls : List ℕ) (xs : List α) {u : List α} {a : α},
      u ∈ splitByLengths ls xs → a ∈ u → a ∈ xs
  | [], _, _, _, h, _ => by simp [splitByLengths] at h
  | k :: ks, xs, u, a, hu, ha => by
    simp only [splitByLengths, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact List.mem_of_mem_take ha
    · exact List.mem_of_mem_drop (mem_of_mem_splitByLengths ks (xs.drop k) hu ha)

private def prefixSums : List ℕ → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | k :: ks, acc => (acc, k) :: prefixSums ks (acc + k)

private theorem splitByLengths_eq_prefixSums {α : Type} :
    ∀ (ls : List ℕ) (xs : List α) (acc : ℕ),
      splitByLengths ls (xs.drop acc) =
        (prefixSums ls acc).map (fun p => (xs.drop p.1).take p.2)
  | [], _, _ => rfl
  | k :: ks, xs, acc => by
    simp only [splitByLengths, prefixSums, List.map_cons, List.drop_drop, Nat.add_comm]
    congr 1
    have := splitByLengths_eq_prefixSums ks xs (acc + k)
    simpa [Nat.add_comm] using this

private theorem splitByLengths_eq {α : Type} (ls : List ℕ) (xs : List α) :
    splitByLengths ls xs = (prefixSums ls 0).map (fun p => (xs.drop p.1).take p.2) := by
  simpa using splitByLengths_eq_prefixSums ls xs 0

/-- Compile a list of level-`s` normalized formulas into circuit gates starting at wire `base`
(where `base ≥ 2 * n + 2`), returning `(newGates, outputWires)`. -/
@[expose] def compileLevel (topAnd : Bool) :
    (s : ℕ) → (n base : ℕ) → List (NormFormula s) → List (Unbounded.Op × List ℕ) × List ℕ
  | 0, n, _, fs => ([], fs.map (litWire n))
  | s + 1, n, base, fs =>
    let children : List (NormFormula s) := fs.flatMap id
    let (gChild, wChild) := compileLevel (!topAnd) s n base children
    let groups : List (List ℕ) := splitByLengths (fs.map List.length) wChild
    let gTop : List (Unbounded.Op × List ℕ) :=
      groups.map fun ws =>
        (if topAnd then Unbounded.Op.and ws.length else Unbounded.Op.or ws.length, ws)
    (gChild ++ gTop, (List.range fs.length).map (base + gChild.length + ·))

private theorem compileLevel_out_length (topAnd : Bool) :
    ∀ (s n base : ℕ) (fs : List (NormFormula s)),
      (compileLevel topAnd s n base fs).2.length = fs.length
  | 0, _, _, fs => by simp [compileLevel]
  | _ + 1, _, _, fs => by simp [compileLevel]

private theorem compileLevel_out_lt (topAnd : Bool) :
    ∀ (s n base : ℕ) (fs : List (NormFormula s)),
      2 * n + 2 ≤ base →
      ∀ w ∈ (compileLevel topAnd s n base fs).2,
        w < base + (compileLevel topAnd s n base fs).1.length
  | 0, n, base, fs, hbase, w, hw => by
    simp only [compileLevel, List.mem_map] at hw
    obtain ⟨lit, _, rfl⟩ := hw
    simp only [compileLevel, List.length_nil, Nat.add_zero, litWire]
    split_ifs <;> omega
  | s + 1, n, base, fs, hbase, w, hw => by
    simp only [compileLevel, List.mem_map, List.mem_range] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    simp only [compileLevel, List.length_append, List.length_map, length_splitByLengths]
    omega

private theorem compileLevel_isCodeFrom (topAnd : Bool) :
    ∀ (s n base : ℕ) (fs : List (NormFormula s)),
      2 * n + 2 ≤ base → n ≤ base →
      Program.IsCodeFrom Unbounded.signature n (base - n) (compileLevel topAnd s n base fs).1
  | 0, _, _, _, _, _ => Program.isCodeFrom_of_forall (by simp [compileLevel])
  | s + 1, n, base, fs, hbase, hnb => by
    dsimp only [compileLevel]
    rw [Program.isCodeFrom_append]
    have ih := compileLevel_isCodeFrom (!topAnd) s n base (fs.flatMap id) hbase hnb
    refine ⟨ih, Program.isCodeFrom_of_forall (List.forall_mem_map.2 fun ws hws => ?_)⟩
    refine ⟨by cases topAnd <;> rfl, fun w hw => ?_⟩
    have hmem : w ∈ (compileLevel (!topAnd) s n base (fs.flatMap id)).2 :=
      mem_of_mem_splitByLengths _ _ hws hw
    have hlt := compileLevel_out_lt (!topAnd) s n base (fs.flatMap id) hbase w hmem
    omega

private theorem evalCode_normBaseGates (x : List Bool) :
    evalCode Unbounded.interpretation false x (normBaseGates x.length) =
      x ++ x.map (!·) ++ [false, true] := by
  rw [normBaseGates, evalCode_append]
  have h1 : evalCode Unbounded.interpretation false x
      ((List.range x.length).map fun i => (Unbounded.Op.not, [i])) = x ++ x.map (!·) := by
    rw [evalCode_layer]
    · simp only [List.map_map]
      congr 1
      refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      simp only [List.length_map, List.length_range] at h₁
      simp [List.getElem?_eq_getElem h₁]
    · exact List.forall_mem_map.2 fun j hj _ hi => by simp_all
  rw [h1, evalCode_layer]
  · simp [Unbounded.interpretation]
  · intro g hg i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp at hi

private theorem getD_normBase_litWire {n : ℕ} (x : Cslib.BitString n) (lit : ℕ × Bool) :
    (List.ofFn x ++ (List.ofFn x).map (!·) ++ [false, true]).getD (litWire n lit) false =
      evalNorm true (t := 0) lit (bitAssign x) := by
  rcases lit with ⟨v, pos⟩
  simp only [litWire, evalNorm, bitAssign]
  by_cases hv : v < n
  · simp only [hv, ↓reduceIte, ↓reduceDIte]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hlen : (List.ofFn x).length = n := List.length_ofFn
      have hlt : n + v < (List.ofFn x ++ (List.ofFn x).map (!·)).length := by simp; omega
      rw [List.getD_append _ _ _ _ hlt,
        List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left,
        List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_ofFn]
    · simp only [↓reduceIte]
      have hlt1 : v < (List.ofFn x).length := by simp [hv]
      have hlt2 : v < (List.ofFn x ++ (List.ofFn x).map (!·)).length := by simp; omega
      rw [List.getD_append _ _ _ _ hlt2, List.getD_append _ _ _ _ hlt1,
        List.getD_eq_getElem _ _ hlt1, List.getElem_ofFn]
  · simp only [hv, ↓reduceIte, ↓reduceDIte]
    have hlen : (List.ofFn x ++ (List.ofFn x).map (!·)).length = 2 * n := by simp; omega
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [show 2 * n + 1 = (List.ofFn x ++ (List.ofFn x).map (!·)).length + 1 by omega,
        List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      rfl
    · simp only [↓reduceIte]
      rw [← hlen, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      rfl

private theorem evalCode_compileLevel (topAnd : Bool) :
    ∀ (s : ℕ) {n : ℕ} (x : Cslib.BitString n) (vals : List Bool),
      (∀ lit : ℕ × Bool, vals.getD (litWire n lit) false =
        evalNorm true (t := 0) lit (bitAssign x)) →
      2 * n + 2 ≤ vals.length →
      ∀ (fs : List (NormFormula s)),
      let (g, outs) := compileLevel topAnd s n vals.length fs
      let vals' := evalCode Unbounded.interpretation false vals g
      outs.map (fun w => vals'.getD w false) = fs.map (fun f => evalNorm topAnd f (bitAssign x))
  | 0, n, x, vals, hprefix, _, fs => by
    simp only [compileLevel, evalCode, List.foldl_nil, List.map_map]
    refine List.map_congr_left fun lit _ => ?_
    simpa [evalNorm] using hprefix lit
  | s + 1, n, x, vals, hprefix, hlen, fs => by
    dsimp only [compileLevel]
    set children := fs.flatMap id
    set res := compileLevel (!topAnd) s n vals.length children
    set gChild := res.1
    set wChild := res.2
    set vals₁ := evalCode Unbounded.interpretation false vals gChild
    have hvals₁_len : vals₁.length = vals.length + gChild.length := length_evalCode _ _ _ _
    have ih := evalCode_compileLevel (!topAnd) s x vals hprefix hlen children
    dsimp only at ih
    have hwChild_lt : ∀ w ∈ wChild, w < vals₁.length := fun w hw => by
      rw [hvals₁_len]
      exact compileLevel_out_lt (!topAnd) s n vals.length children hlen w hw
    have hsplit_lt : ∀ g ∈ (splitByLengths (fs.map List.length) wChild).map
        (fun ws => (if topAnd then Unbounded.Op.and ws.length else Unbounded.Op.or ws.length, ws)),
        ∀ w ∈ g.2, w < vals₁.length := by
      intro g hg w hw
      obtain ⟨ws, hws, rfl⟩ := List.mem_map.1 hg
      exact hwChild_lt w (mem_of_mem_splitByLengths _ _ hws hw)
    have hlayer := evalCode_layer Unbounded.interpretation false vals₁ _ hsplit_lt
    rw [evalCode_append]
    change (List.map (fun w =>
      (evalCode Unbounded.interpretation false vals₁ _).getD w false) _) = _
    rw [hlayer]
    set groups := splitByLengths (fs.map List.length) wChild
    set layerVals := groups.map fun ws =>
      Unbounded.interpretation
        (if topAnd then Unbounded.Op.and ws.length else Unbounded.Op.or ws.length)
        (fun a => ws[a.val]?.elim false fun x => vals₁.getD x false)
    have hlayer_eq : (groups.map fun ws =>
        (if topAnd then Unbounded.Op.and ws.length else Unbounded.Op.or ws.length, ws)).map
        (fun g => Unbounded.interpretation g.1 fun a => g.2[a.val]?.elim false fun x =>
          vals₁.getD x false) = layerVals := by
      simp [layerVals, List.map_map]
    rw [hlayer_eq]
    have hgroups_map : groups.map (List.map fun w => vals₁.getD w false) =
        fs.map (List.map fun c => evalNorm (!topAnd) c (bitAssign x)) := by
      dsimp only [groups]
      rw [← splitByLengths_map, ih]
      have hfm : (fs.flatMap id).map (fun c => evalNorm (!topAnd) c (bitAssign x)) =
          fs.flatMap (fun f => f.map (fun c => evalNorm (!topAnd) c (bitAssign x))) := by
        rw [List.map_flatMap]; rfl
      have hlenmap : fs.map List.length =
          fs.map (fun f => (f.map (fun c => evalNorm (!topAnd) c (bitAssign x))).length) := by
        simp
      rw [hfm, hlenmap, splitByLengths_flatMap]
    have hlayer_len : layerVals.length = fs.length := by
      simp [layerVals, groups, length_splitByLengths]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.length_map, List.length_range] at h₁
    simp only [List.getElem_map, List.getElem_range]
    rw [← hvals₁_len, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by omega)]
    have hi : i < fs.length := by simpa using h₁
    have hgi : i < groups.length := by simp [groups, length_splitByLengths, hi]
    have hgr_eq : (groups[i]'hgi).map (fun w => vals₁.getD w false) =
        (fs[i]'hi).map (fun c => evalNorm (!topAnd) c (bitAssign x)) := by
      have := congrArg (fun l => l[i]?) hgroups_map
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hgi,
        Option.map_some, Option.some.injEq] at this
      exact this
    simp only [layerVals, List.getElem_map]
    cases topAnd
    · simp only [evalNorm, Bool.false_eq_true, ↓reduceIte]
      change Unbounded.interpretation (Unbounded.Op.or _) _ = _
      rw [Bool.eq_iff_iff, Unbounded.interpretation_or, decide_eq_true_eq]
      have hiff : (∃ j : Fin (groups[i]'hgi).length,
          ((groups[i]'hgi)[j.val]?).elim false (fun w => vals₁.getD w false) = true) ↔
          ((groups[i]'hgi).map (fun w => vals₁.getD w false)).any id = true := by
        simp only [List.any_map, List.any_eq_true, id_eq, Function.comp_apply,
          List.mem_iff_getElem]
        constructor
        · rintro ⟨j, hj⟩
          refine ⟨_, ⟨j.val, j.isLt, rfl⟩, ?_⟩
          simpa [List.getElem?_eq_getElem j.isLt] using hj
        · rintro ⟨w, ⟨j, hj, rfl⟩, hw⟩
          exact ⟨⟨j, hj⟩, by simpa [List.getElem?_eq_getElem hj] using hw⟩
      rw [hiff, hgr_eq]
      simp [List.any_map]
    · simp only [evalNorm, ↓reduceIte]
      change Unbounded.interpretation (Unbounded.Op.and _) _ = _
      rw [Bool.eq_iff_iff, Unbounded.interpretation_and, decide_eq_true_eq]
      have hiff : (∀ j : Fin (groups[i]'hgi).length,
          ((groups[i]'hgi)[j.val]?).elim false (fun w => vals₁.getD w false) = true) ↔
          ((groups[i]'hgi).map (fun w => vals₁.getD w false)).all id = true := by
        simp only [List.all_map, List.all_eq_true, id_eq, Function.comp_apply,
          List.mem_iff_getElem]
        constructor
        · rintro h w ⟨j, hj, rfl⟩
          simpa [List.getElem?_eq_getElem hj] using h ⟨j, hj⟩
        · intro h j
          simpa [List.getElem?_eq_getElem j.isLt] using h _ ⟨j.val, j.isLt, rfl⟩
      rw [hiff, hgr_eq]
      simp [List.all_map]

private theorem le_of_mem_evalCode_compileLevel (cost : Unbounded.Op → ℕ) (cStep : ℕ)
    (hcost : ∀ op, cost op ≤ cStep) (topAnd : Bool) :
    ∀ (s n : ℕ) (vals : List ℕ) (b0 : ℕ),
      2 * n + 2 ≤ vals.length →
      (∀ v ∈ vals, v ≤ b0) →
      ∀ (fs : List (NormFormula s)),
        ∀ v ∈ evalCode (depthInterpretation (σ := Unbounded.signature) cost) 0 vals
          (compileLevel topAnd s n vals.length fs).1,
          v ≤ b0 + s * cStep
  | 0, _, vals, b0, _, hvals, _ => by
    simpa [compileLevel, evalCode] using hvals
  | s + 1, n, vals, b0, hlen, hvals, fs => by
    dsimp only [compileLevel]
    rw [evalCode_append]
    set children := fs.flatMap id
    set res := compileLevel (!topAnd) s n vals.length children
    have ih := le_of_mem_evalCode_compileLevel cost cStep hcost (!topAnd) s n vals b0 hlen hvals
      children
    have hvals₁_len : (evalCode (depthInterpretation (σ := Unbounded.signature) cost) 0 vals
        res.1).length = vals.length + res.1.length := length_evalCode _ _ _ _
    have hle := le_of_mem_evalCode_depth_layer (σ := Unbounded.signature) cost
      (evalCode (depthInterpretation (σ := Unbounded.signature) cost) 0 vals res.1)
      ((splitByLengths (fs.map List.length) res.2).map fun ws =>
        (if topAnd then Unbounded.Op.and ws.length else Unbounded.Op.or ws.length, ws))
      (fun g hg w hw => by
        obtain ⟨ws, hws, rfl⟩ := List.mem_map.1 hg
        rw [hvals₁_len]
        exact compileLevel_out_lt (!topAnd) s n vals.length children hlen w
          (mem_of_mem_splitByLengths _ _ hws hw))
      ih
      (c := cStep) (List.forall_mem_map.2 fun _ _ => hcost _)
    intro v hv
    have := hle v hv
    have hadd : b0 + (s + 1) * cStep = b0 + s * cStep + cStep := by ring
    omega

/-- Circuit code compiled from a `NormSATInstance t`. -/
@[expose] def normCircuitCode {t : ℕ} (I : NormSATInstance t) :
    List (Unbounded.Op × List ℕ) × List ℕ :=
  let (g, outs) := compileLevel true t I.numVars (2 * I.numVars + 2) [I.formula]
  (normBaseGates I.numVars ++ g, [outs.headD 0])

theorem isSome_ofCode_normCircuitCode {t : ℕ} (I : NormSATInstance t) :
    (Circuit.ofCode I.numVars 1 (normCircuitCode I) :
      Option (Circuit Unbounded.signature _ 1)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  dsimp only [normCircuitCode]
  have hbase : Program.IsCodeFrom Unbounded.signature I.numVars 0 (normBaseGates I.numVars) := by
    rw [normBaseGates, Program.isCodeFrom_append]
    refine ⟨Program.isCodeFrom_of_forall (List.forall_mem_map.2 fun i hi =>
        ⟨rfl, fun _ hx => by simp_all⟩),
      Program.isCodeFrom_of_forall fun g hg => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact ⟨rfl, by simp⟩
  have hblen : (normBaseGates I.numVars).length = I.numVars + 2 := by
    simp [normBaseGates]
  have hcomp : Program.IsCodeFrom Unbounded.signature I.numVars (0 + (I.numVars + 2))
      (compileLevel true t I.numVars (2 * I.numVars + 2) [I.formula]).1 := by
    have := compileLevel_isCodeFrom true t I.numVars (2 * I.numVars + 2) [I.formula]
      le_rfl (by omega)
    simpa [show 2 * I.numVars + 2 - I.numVars = 0 + (I.numVars + 2) by omega] using this
  refine ⟨by rw [Program.isCodeFrom_append, hblen]; exact ⟨hbase, hcomp⟩, rfl, ?_⟩
  intro w hw
  simp only [List.mem_singleton] at hw
  subst hw
  have houtlen : (compileLevel true t I.numVars (2 * I.numVars + 2) [I.formula]).2.length = 1 :=
    compileLevel_out_length true t I.numVars (2 * I.numVars + 2) [I.formula]
  have hmem : (compileLevel true t I.numVars (2 * I.numVars + 2) [I.formula]).2.headD 0 ∈
      (compileLevel true t I.numVars (2 * I.numVars + 2) [I.formula]).2 := by
    cases h : (compileLevel true t I.numVars (2 * I.numVars + 2) [I.formula]).2 with
    | nil => simp [h] at houtlen
    | cons a as => simp
  have hlt := compileLevel_out_lt true t I.numVars (2 * I.numVars + 2) [I.formula] le_rfl _ hmem
  simp only [List.length_append, hblen]
  omega

/-- Compiled `Unbounded.signature` circuit of `I : NormSATInstance t`. -/
@[expose] def normToCircuit {t : ℕ} (I : NormSATInstance t) :
    Σ n, Circuit Unbounded.signature n 1 :=
  ⟨I.numVars, (Circuit.ofCode _ 1 (normCircuitCode I)).get (isSome_ofCode_normCircuitCode I)⟩

private theorem code_normToCircuit {t : ℕ} (I : NormSATInstance t) :
    (normToCircuit I).2.code = normCircuitCode I :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

private theorem eval_normToCircuit {t : ℕ} (I : NormSATInstance t)
    (x : Cslib.BitString (normToCircuit I).1) :
    (normToCircuit I).2.eval Unbounded.interpretation x 0 =
      evalNorm true I.formula (bitAssign x) := by
  have hout : ((normToCircuit I).2.outputs 0).toNat =
      (compileLevel true t I.numVars (2 * I.numVars + 2) [I.formula]).2.headD 0 :=
    congrArg (fun c => c.2.headD 0) (code_normToCircuit I)
  rw [Circuit.eval_eq_getD _ _ false, hout, code_normToCircuit]
  dsimp only [normCircuitCode]
  rw [evalCode_append]
  have hfst : (normToCircuit I).1 = I.numVars := rfl
  have hlenx : (List.ofFn x).length = I.numVars := by rw [List.length_ofFn, hfst]
  have hbase : evalCode Unbounded.interpretation false (List.ofFn x) (normBaseGates I.numVars) =
      List.ofFn x ++ (List.ofFn x).map (!·) ++ [false, true] := by
    simpa [hlenx] using evalCode_normBaseGates (List.ofFn x)
  rw [hbase]
  set vals := List.ofFn x ++ (List.ofFn x).map (!·) ++ [false, true]
  have hvalslen : vals.length = 2 * I.numVars + 2 := by simp [vals, hlenx]; omega
  have hres := evalCode_compileLevel true t (n := I.numVars) x vals (getD_normBase_litWire x)
    (by omega) [I.formula]
  rw [hvalslen] at hres
  dsimp only at hres
  have houtlen := compileLevel_out_length true t I.numVars (2 * I.numVars + 2) [I.formula]
  cases h : (compileLevel true t I.numVars (2 * I.numVars + 2) [I.formula]).2 with
  | nil => simp [h] at houtlen
  | cons a as =>
    rw [h] at hres
    simp only [List.map_cons, List.cons.injEq] at hres
    rw [List.headD_cons]
    exact hres.1

theorem weft_normToCircuit_le {t : ℕ} (I : NormSATInstance t) :
    (normToCircuit I).2.weft ≤ t := by
  refine Circuit.depthWith_le_of_evalCode _ _ fun v hv => ?_
  rw [code_normToCircuit] at hv
  dsimp only [normCircuitCode] at hv
  rw [evalCode_append] at hv
  have hnot0 : largeGateCost Unbounded.signature Unbounded.Op.not ≤ 0 := by decide
  have hbase : ∀ u ∈ evalCode (depthInterpretation (σ := Unbounded.signature)
      (largeGateCost Unbounded.signature)) 0 (List.replicate I.numVars 0) (normBaseGates I.numVars),
      u ≤ 0 := by
    rw [normBaseGates, evalCode_append]
    have h1 := le_of_mem_evalCode_depth_layer (largeGateCost Unbounded.signature)
      (List.replicate I.numVars 0)
      ((List.range I.numVars).map fun i => (Unbounded.Op.not, [i]))
      (List.forall_mem_map.2 fun j hj _ hi => by simp_all)
      (D := 0) (fun _ hu => (List.eq_of_mem_replicate hu).le)
      (c := 0) (List.forall_mem_map.2 fun _ _ => hnot0)
    have h2 := le_of_mem_evalCode_depth_layer (largeGateCost Unbounded.signature)
      (evalCode (depthInterpretation (σ := Unbounded.signature)
        (largeGateCost Unbounded.signature)) 0 (List.replicate I.numVars 0)
        ((List.range I.numVars).map fun i => (Unbounded.Op.not, [i])))
      [(Unbounded.Op.or 0, []), (Unbounded.Op.and 0, [])]
      (fun g hg i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> simp at hi)
      (D := 0) (fun u hu => by simpa using h1 u hu)
      (c := 0) (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> decide)
    intro u hu; simpa using h2 u hu
  have hblen : (evalCode (depthInterpretation (σ := Unbounded.signature)
      (largeGateCost Unbounded.signature)) 0 (List.replicate I.numVars 0)
      (normBaseGates I.numVars)).length = 2 * I.numVars + 2 := by
    simp [length_evalCode, normBaseGates]; omega
  have hstep := le_of_mem_evalCode_compileLevel (largeGateCost Unbounded.signature) 1
    (fun op => largeGateCost_le_one (σ := Unbounded.signature) op) true t I.numVars _ 0
    (by omega) hbase [I.formula]
  rw [hblen] at hstep
  have := hstep v hv
  omega

theorem depth_normToCircuit_le {t : ℕ} (I : NormSATInstance t) :
    (normToCircuit I).2.depth ≤ t + 1 := by
  rw [← Circuit.depthWith_one]
  refine Circuit.depthWith_le_of_evalCode _ _ fun v hv => ?_
  rw [code_normToCircuit] at hv
  dsimp only [normCircuitCode] at hv
  rw [evalCode_append] at hv
  have hbase : ∀ u ∈ evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
      (List.replicate I.numVars 0) (normBaseGates I.numVars), u ≤ 1 := by
    rw [normBaseGates, evalCode_append]
    have h1 := le_of_mem_evalCode_depth_layer (σ := Unbounded.signature) (1 : Unbounded.Op → ℕ)
      (List.replicate I.numVars 0)
      ((List.range I.numVars).map fun i => (Unbounded.Op.not, [i]))
      (List.forall_mem_map.2 fun j hj _ hi => by simp_all)
      (D := 0) (fun _ hu => (List.eq_of_mem_replicate hu).le)
      (c := 1) (List.forall_mem_map.2 fun _ _ => le_rfl)
    intro u hu
    rw [evalCode_layer] at hu
    · simp only [List.mem_append, List.mem_map] at hu
      rcases hu with hu | ⟨g, hg, rfl⟩
      · simpa using h1 u hu
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;>
          simp [depthInterpretation]
    · intro g hg i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp at hi
  have hblen : (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
      (List.replicate I.numVars 0) (normBaseGates I.numVars)).length = 2 * I.numVars + 2 := by
    simp [length_evalCode, normBaseGates]; omega
  have hstep := le_of_mem_evalCode_compileLevel 1 1 (fun _ => le_rfl) true t I.numVars _ 1
    (by omega) hbase [I.formula]
  rw [hblen] at hstep
  have := hstep v hv
  omega

/-- The `WCSInstance t (t + 1)` associated with `I : NormSATInstance t`. -/
@[expose] def normToWCS {t : ℕ} (I : NormSATInstance t) : WCSInstance t (t + 1) :=
  ⟨⟨normToCircuit I, weft_normToCircuit_le I, depth_normToCircuit_le I⟩, I.weight⟩

theorem normToWCS_mem_iff {t : ℕ} (I : NormSATInstance t) :
    normToWCS I ∈ WCS t (t + 1) ↔ I ∈ WeightedNormSAT t := by
  simp only [normToWCS, mem_WCS, WeightedNormSAT, Set.mem_ofPred_eq, Circuit.SatisfiableWithWeight,
    eval_normToCircuit]
  rfl

/-! ### Polynomial-time compilation of `NormFormula t` to `WCS t (t + 1)` -/

private theorem computableInPolyTime_prefixSums :
    ComputableInPolyTime (fun p : List ℕ × ℕ => prefixSums p.1 p.2)
      (encPair (encList encUnary) encUnary) (encList (encPair encUnary encUnary)) := by
  have heq : (fun p : List ℕ × ℕ => prefixSums p.1 p.2) =
      fun p => (List.range p.1.length).map fun i => (p.2 + (p.1.take i).sum, p.1.getD i 0) := by
    funext ⟨ls, acc⟩
    induction ls generalizing acc with
    | nil => rfl
    | cons k ks ih =>
      simp only [prefixSums, List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.take_zero, List.sum_nil, Nat.add_zero, List.getD_cons_zero]
      congr 1
      rw [ih (acc + k), List.map_map]
      refine List.map_congr_left fun i _ => ?_
      simp [List.take_succ_cons, List.sum_cons, Nat.add_assoc]
  rw [heq]
  have htake : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.1.take q.2)
      (encPair (encPair (encList encUnary) encUnary) encUnary) (encList encUnary) :=
    ComputableInPolyTime.listTakeWithInput (by fun_prop) (by fun_prop)
  have hfold : ComputableInPolyTime (fun l : List ℕ => l.sum) (encList encUnary) encUnary := by
    have : (fun l : List ℕ => l.sum) = fun l => l.foldl (fun a b : ℕ => a + b) (0 : ℕ) := by
      funext l; exact List.sum_eq_foldl (xs := l)
    rw [this]
    have hlen_le : ∀ (l : List ℕ) (acc : ℕ) (a : ℕ), a ∈ l →
        (encUnary (acc + a)).length ≤ (encUnary acc).length + (encList encUnary l).length := by
      intro l acc a ha
      have h1 := length_le_encList_of_mem encUnary ha
      have hu : ∀ m : ℕ, (encUnary m).length = m := fun m => by
        change (List.replicate m true).length = m; simp
      rw [hu] at h1
      rw [hu, hu]
      omega
    exact ComputableInPolyTime.foldlWithInput_of_bounded_growth
      (encA := encUnary) (encL := encList encUnary) (step := fun _ acc a => acc + a)
      (.const 0) ⟨.id', by fun_prop, inferInstance, inferInstance⟩
      ⟨.self, fun l acc a ha => hlen_le l acc a ha⟩
  have hsum : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => (q.1.1.take q.2).sum)
      (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary :=
    hfold.comp htake
  have hgetD : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.1.getD q.2 0)
      (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary :=
    ComputableInPolyTime.listGetDWithInput (fallback := 0) (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (by fun_prop))
    ((ComputableInPolyTime.unary_add' (by fun_prop) hsum).prod hgetD)

private theorem computableInPolyTime_splitByLengths {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List ℕ × List α => splitByLengths p.1 p.2)
      (encPair (encList encUnary) (encList encA)) (encList (encList encA)) := by
  have heq : (fun p : List ℕ × List α => splitByLengths p.1 p.2) =
      fun p => (prefixSums p.1 0).map fun q => (p.2.drop q.1).take q.2 := by
    funext ⟨ls, xs⟩
    exact splitByLengths_eq ls xs
  rw [heq]
  have hps : ComputableInPolyTime (fun p : List ℕ × List α => prefixSums p.1 0)
      (encPair (encList encUnary) (encList encA)) (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_prefixSums.comp ((ComputableInPolyTime.fst _ _).prod (.const 0))
  refine ComputableInPolyTime.mapWithInput hps ?_
  exact ComputableInPolyTime.listTakeWithInput
    (ComputableInPolyTime.listDropWithInput (by fun_prop) (by fun_prop))
    (by fun_prop)

private theorem computableInPolyTime_compileLevel (topAnd : Bool) :
    ∀ (s : ℕ),
      ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List (NormFormula s) => compileLevel topAnd s p.1.1 p.1.2 p.2)
        (encPair (encPair encUnary encUnary) (encList (encNormFormula s)))
        (encPair (encList (Circuit.encGate Unbounded.encOp)) (encList encNat))
  | 0 => by
    change ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (ℕ × Bool) =>
        (([] : List (Unbounded.Op × List ℕ)), p.2.map (litWire p.1.1)))
      (encPair (encPair encUnary encUnary) (encList (encPair encNat encBool)))
      (encPair (encList (Circuit.encGate Unbounded.encOp)) (encList encNat))
    refine (ComputableInPolyTime.const (encOut := encList (Circuit.encGate Unbounded.encOp))
      []).prod (ComputableInPolyTime.mapWithInput (by fun_prop) ?_)
    have hlit : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List (ℕ × Bool)) × (ℕ × Bool) => litWire q.1.1.1 q.2)
        (encPair (encPair (encPair encUnary encUnary) (encList (encPair encNat encBool)))
          (encPair encNat encBool)) encNat := by
      unfold litWire
      have hb := ComputableInPolyTime.unary_to_binary
      have hnb : ComputableInPolyTime
          (fun q : ((ℕ × ℕ) × List (ℕ × Bool)) × (ℕ × Bool) => q.1.1.1)
          (encPair (encPair (encPair encUnary encUnary) (encList (encPair encNat encBool)))
            (encPair encNat encBool)) encNat :=
        hb.comp (by fun_prop)
      have hv : ComputableInPolyTime
          (fun q : ((ℕ × ℕ) × List (ℕ × Bool)) × (ℕ × Bool) => q.2.1)
          (encPair (encPair (encPair encUnary encUnary) (encList (encPair encNat encBool)))
            (encPair encNat encBool)) encNat := by
        fun_prop
      have hpos : ComputableInPolyTime
          (fun q : ((ℕ × ℕ) × List (ℕ × Bool)) × (ℕ × Bool) => q.2.2)
          (encPair (encPair (encPair encUnary encUnary) (encList (encPair encNat encBool)))
            (encPair encNat encBool)) encBool := by
        fun_prop
      have hlt : ComputableInPolyTime
          (fun q : ((ℕ × ℕ) × List (ℕ × Bool)) × (ℕ × Bool) => decide (q.2.1 < q.1.1.1))
          (encPair (encPair (encPair encUnary encUnary) (encList (encPair encNat encBool)))
            (encPair encNat encBool)) encBool :=
        ComputableInPolyTime.binary_lt' hv hnb
      have h2n : ComputableInPolyTime
          (fun q : ((ℕ × ℕ) × List (ℕ × Bool)) × (ℕ × Bool) => 2 * q.1.1.1)
          (encPair (encPair (encPair encUnary encUnary) (encList (encPair encNat encBool)))
            (encPair encNat encBool)) encNat := by
        simpa [Nat.two_mul] using ComputableInPolyTime.binary_add' hnb hnb
      exact (ComputableInPolyTime.ite' hlt
        (ComputableInPolyTime.ite' hpos hv (ComputableInPolyTime.binary_add' hnb hv))
        (ComputableInPolyTime.ite' hpos h2n
          (ComputableInPolyTime.binary_add' h2n
            (ComputableInPolyTime.const (encOut := encNat) 1)))).of_enc_eq fun q => by
        simp [decide_eq_true_eq]
    exact hlit
  | s + 1 => by
    have ih := computableInPolyTime_compileLevel (!topAnd) s
    let encIn := encPair (encPair encUnary encUnary) (encList (encNormFormula (s + 1)))
    have hch : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List (NormFormula (s + 1)) => p.2.flatMap id)
        encIn (encList (encNormFormula s)) :=
      ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.snd _ _)
    have hrec : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List (NormFormula (s + 1)) =>
          compileLevel (!topAnd) s p.1.1 p.1.2 (p.2.flatMap id))
        encIn (encPair (encList (Circuit.encGate Unbounded.encOp)) (encList encNat)) :=
      ih.comp ((ComputableInPolyTime.fst _ _).prod hch)
    have hgChild : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List (NormFormula (s + 1)) =>
          (compileLevel (!topAnd) s p.1.1 p.1.2 (p.2.flatMap id)).1)
        encIn (encList (Circuit.encGate Unbounded.encOp)) :=
      (ComputableInPolyTime.fst _ _).comp hrec
    have hwChild : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List (NormFormula (s + 1)) =>
          (compileLevel (!topAnd) s p.1.1 p.1.2 (p.2.flatMap id)).2)
        encIn (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp hrec
    have hls : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List (NormFormula (s + 1)) => p.2.map List.length)
        encIn (encList encUnary) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.length_list (encNormFormula s)).comp (ComputableInPolyTime.snd _ _))
    have hgroups : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List (NormFormula (s + 1)) =>
          splitByLengths (p.2.map List.length)
            (compileLevel (!topAnd) s p.1.1 p.1.2 (p.2.flatMap id)).2)
        encIn (encList (encList encNat)) :=
      (computableInPolyTime_splitByLengths encNat).comp (hls.prod hwChild)
    have hop : ComputableInPolyTime
        (fun ws : List ℕ =>
          ((if topAnd then Unbounded.Op.and ws.length else Unbounded.Op.or ws.length, ws) :
            Unbounded.Op × List ℕ))
        (encList encNat) (Circuit.encGate Unbounded.encOp) := by
      cases topAnd
      · exact (Unbounded.computableInPolyTime_or.comp
          (ComputableInPolyTime.length_list encNat)).prod .id'
      · exact (Unbounded.computableInPolyTime_and.comp
          (ComputableInPolyTime.length_list encNat)).prod .id'
    have hgTop : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List (NormFormula (s + 1)) =>
          (splitByLengths (p.2.map List.length)
            (compileLevel (!topAnd) s p.1.1 p.1.2 (p.2.flatMap id)).2).map
            fun ws => (if topAnd then Unbounded.Op.and ws.length else Unbounded.Op.or ws.length,
              ws))
        encIn (encList (Circuit.encGate Unbounded.encOp)) :=
      ComputableInPolyTime.mapWithInput hgroups (hop.comp (ComputableInPolyTime.snd _ _))
    have houts : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List (NormFormula (s + 1)) =>
          (List.range p.2.length).map
            (p.1.2 + (compileLevel (!topAnd) s p.1.1 p.1.2 (p.2.flatMap id)).1.length + ·))
        encIn (encList encNat) := by
      have hrange : ComputableInPolyTime
          (fun p : (ℕ × ℕ) × List (NormFormula (s + 1)) => List.range p.2.length)
          encIn (encList encUnary) :=
        ComputableInPolyTime.range.comp
          ((ComputableInPolyTime.length_list (encNormFormula (s + 1))).comp
            (ComputableInPolyTime.snd _ _))
      have hbase : ComputableInPolyTime
          (fun p : (ℕ × ℕ) × List (NormFormula (s + 1)) => p.1.2) encIn encUnary :=
        (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
      have hglen : ComputableInPolyTime
          (fun p : (ℕ × ℕ) × List (NormFormula (s + 1)) =>
            (compileLevel (!topAnd) s p.1.1 p.1.2 (p.2.flatMap id)).1.length) encIn encUnary :=
        (ComputableInPolyTime.length_list (Circuit.encGate Unbounded.encOp)).comp hgChild
      refine ComputableInPolyTime.mapWithInput hrange ?_
      exact ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (hbase.comp (ComputableInPolyTime.fst _ _))
            (hglen.comp (ComputableInPolyTime.fst _ _)))
          (ComputableInPolyTime.snd _ _))
    exact (hgChild.listAppend' hgTop).prod houts

theorem computableInPolyTime_normToWCS (t : ℕ) :
    ComputableInPolyTime (normToWCS (t := t)) (encNormSAT t) (encWCS t (t + 1)) := by
  have hn := computableInPolyTime_normSAT_numVars t
  have hf := computableInPolyTime_normSAT_formula t
  have hk := computableInPolyTime_normSAT_weight t
  have hbase : ComputableInPolyTime (fun I : NormSATInstance t => normBaseGates I.numVars)
      (encNormSAT t) (encList (Circuit.encGate Unbounded.encOp)) := by
    have hnot : ComputableInPolyTime
        (fun I : NormSATInstance t =>
          (List.range I.numVars).map fun i => ((Unbounded.Op.not, [i]) : Unbounded.Op × List ℕ))
        (encNormSAT t) (encList (Circuit.encGate Unbounded.encOp)) := by
      have hstep : ComputableInPolyTime
          (fun i : ℕ => ((Unbounded.Op.not, [i]) : Unbounded.Op × List ℕ))
          encUnary (Circuit.encGate Unbounded.encOp) :=
        (ComputableInPolyTime.const (encOut := Unbounded.encOp) Unbounded.Op.not).prod
          (.cons' ComputableInPolyTime.unary_to_binary (.const []))
      exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn)
        (hstep.comp (ComputableInPolyTime.snd _ _))
    exact hnot.listAppend' (.const [(Unbounded.Op.or 0, []), (Unbounded.Op.and 0, [])])
  have hcomp : ComputableInPolyTime
      (fun I : NormSATInstance t =>
        compileLevel true t I.numVars (2 * I.numVars + 2) [I.formula])
      (encNormSAT t) (encPair (encList (Circuit.encGate Unbounded.encOp)) (encList encNat)) := by
    have h2' : ComputableInPolyTime (fun I : NormSATInstance t => 2 * I.numVars)
        (encNormSAT t) encUnary := by
      simpa [Nat.two_mul] using ComputableInPolyTime.unary_add' hn hn
    have hbaseIdx : ComputableInPolyTime (fun I : NormSATInstance t => 2 * I.numVars + 2)
        (encNormSAT t) encUnary :=
      ComputableInPolyTime.unary_add' h2' (.const 2)
    exact (computableInPolyTime_compileLevel true t).comp
      ((hn.prod hbaseIdx).prod (.cons' hf (.const [])))
  have hcode : ComputableInPolyTime (normCircuitCode (t := t))
      (encNormSAT t) (Circuit.encCode Unbounded.encOp) := by
    have hhead : ComputableInPolyTime
        (fun I : NormSATInstance t =>
          (compileLevel true t I.numVars (2 * I.numVars + 2) [I.formula]).2.headD 0)
        (encNormSAT t) encNat :=
      (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp
        ((ComputableInPolyTime.snd _ _).comp hcomp)
    exact (hbase.listAppend' ((ComputableInPolyTime.fst _ _).comp hcomp)).prod
      (.cons' hhead (.const []))
  refine ((hn.prod hcode).prod hk).of_enc_eq fun I => ?_
  simp only [normToWCS, encWCS_apply, encPair_apply, encWeftCircuit_apply, Circuit.encCircuit_apply,
    code_normToCircuit]
  rfl

/-- **`WeightedNormSAT t` belongs to `W[t]`** for every `t`. -/
theorem WeightedNormSAT_mem_W (t : ℕ) :
    WeightedNormSAT t ∈ W t (encNormSAT t) NormSATInstance.weight :=
  ⟨t + 1, FPTReducible.of_computableInPolyTime (computableInPolyTime_normToWCS t)
    (h := id) (fun _ => le_rfl) fun I => (normToWCS_mem_iff I).symm⟩

/-- `WeightedAntiMonotoneNormSAT t` fpt-reduces to `WeightedNormSAT t`. -/
theorem fptReducible_antiMonotone_normSAT (t : ℕ) :
    FPTReducible (encPureNormSAT t) (encNormSAT t)
      PureNormSATInstance.weight NormSATInstance.weight
      (WeightedAntiMonotoneNormSAT t) (WeightedNormSAT t) :=
  FPTReducible.of_computableInPolyTime
    (f := fun I : PureNormSATInstance t => ⟨I.numVars, I.formula.toNorm false, I.weight⟩)
    (computableInPolyTime_normSAT_mk
      (computableInPolyTime_pureNormSAT_numVars t)
      ((computableInPolyTime_pureToNorm false t).comp
        (computableInPolyTime_pureNormSAT_formula t))
      (computableInPolyTime_pureNormSAT_weight t))
    (h := id) (fun _ => le_rfl) fun I => by
      simp only [WeightedAntiMonotoneNormSAT, WeightedNormSAT, Set.mem_ofPred_eq, evalNorm_toNorm]

/-- `WeightedMonotoneNormSAT t` fpt-reduces to `WeightedNormSAT t`. -/
theorem fptReducible_monotone_normSAT (t : ℕ) :
    FPTReducible (encPureNormSAT t) (encNormSAT t)
      PureNormSATInstance.weight NormSATInstance.weight
      (WeightedMonotoneNormSAT t) (WeightedNormSAT t) :=
  FPTReducible.of_computableInPolyTime
    (f := fun I : PureNormSATInstance t => ⟨I.numVars, I.formula.toNorm true, I.weight⟩)
    (computableInPolyTime_normSAT_mk
      (computableInPolyTime_pureNormSAT_numVars t)
      ((computableInPolyTime_pureToNorm true t).comp
        (computableInPolyTime_pureNormSAT_formula t))
      (computableInPolyTime_pureNormSAT_weight t))
    (h := id) (fun _ => le_rfl) fun I => by
      simp only [WeightedMonotoneNormSAT, WeightedNormSAT, Set.mem_ofPred_eq, evalNorm_toNorm]

/-- **`WeightedAntiMonotoneNormSAT t` belongs to `W[t]`** for every `t`. -/
theorem WeightedAntiMonotoneNormSAT_mem_W (t : ℕ) :
    WeightedAntiMonotoneNormSAT t ∈ W t (encPureNormSAT t) PureNormSATInstance.weight :=
  (fptReducible_antiMonotone_normSAT t).mem_W (WeightedNormSAT_mem_W t)

/-- **`WeightedMonotoneNormSAT t` belongs to `W[t]`** for every `t`. -/
theorem WeightedMonotoneNormSAT_mem_W (t : ℕ) :
    WeightedMonotoneNormSAT t ∈ W t (encPureNormSAT t) PureNormSATInstance.weight :=
  (fptReducible_monotone_normSAT t).mem_W (WeightedNormSAT_mem_W t)

/-! ### Unbounded-depth Boolean formulas (`W[SAT]`) -/

/-- Node operation in a bottom-up Boolean formula tree:
* `0`: conjunction `⋀` of child indices,
* `1`: disjunction `⋁` of child indices,
* `2`: negation `¬` of first child index,
* `3 + 2 * v`: negative literal `¬x_v`,
* `4 + 2 * v`: positive literal `x_v`. -/
abbrev FormulaNode := ℕ × List ℕ

/-- Binary encoding of `FormulaNode`. -/
@[expose] def encFormulaNode : FormulaNode ↪ List Bool :=
  encPair encNat (encList encNat)

/-- Bottom-up evaluation of a list of `FormulaNode`s under assignment `α : ℕ → Bool`. -/
@[expose] def evalFormulaNodes (nodes : List FormulaNode) (α : ℕ → Bool) : List Bool :=
  nodes.foldl (fun vals nd =>
    let v : Bool :=
      if nd.1 == 0 then nd.2.all (fun i => vals.getD i false)
      else if nd.1 == 1 then nd.2.any (fun i => vals.getD i false)
      else if nd.1 == 2 then !(vals.getD (nd.2.headD 0) false)
      else if (nd.1 - 3) % 2 == 0 then !(α ((nd.1 - 3) / 2))
      else α ((nd.1 - 3) / 2)
    vals ++ [v]) []

theorem evalFormulaNodes_eq (nodes : List FormulaNode) (α : ℕ → Bool) :
    evalFormulaNodes nodes α = (
  nodes.foldl (fun vals nd =>
    let v : Bool :=
      if nd.1 == 0 then nd.2.all (fun i => vals.getD i false)
      else if nd.1 == 1 then nd.2.any (fun i => vals.getD i false)
      else if nd.1 == 2 then !(vals.getD (nd.2.headD 0) false)
      else if (nd.1 - 3) % 2 == 0 then !(α ((nd.1 - 3) / 2))
      else α ((nd.1 - 3) / 2)
    vals ++ [v]) []
    ) := rfl

/-- Value of the root (last node) of a `FormulaNode` list (empty list evaluates to `true`). -/
@[expose] def evalFormulaTree (nodes : List FormulaNode) (α : ℕ → Bool) : Bool :=
  if nodes.isEmpty then true
  else (evalFormulaNodes nodes α).getD (nodes.length - 1) false

theorem evalFormulaTree_eq (nodes : List FormulaNode) (α : ℕ → Bool) :
    evalFormulaTree nodes α = (
  if nodes.isEmpty then true
  else (evalFormulaNodes nodes α).getD (nodes.length - 1) false
    ) := rfl

/-- Tree condition (fan-out `≤ 1`, topological order `< i`, distinct children): certifies that
`nodes` is a genuine Boolean formula tree rather than a general DAG. -/
@[expose] def IsFormulaTree (nodes : List FormulaNode) : Prop :=
  (∀ i (hi : i < nodes.length), ∀ c ∈ nodes[i].2, c < i) ∧
  (∀ c < nodes.length,
    ((nodes.zipIdx.filter fun p => c ∈ p.1.2).map Prod.snd).length ≤ 1) ∧
  (∀ i (hi : i < nodes.length), nodes[i].2.Nodup)

theorem IsFormulaTree_eq (nodes : List FormulaNode) :
    IsFormulaTree nodes = (
  (∀ i (hi : i < nodes.length), ∀ c ∈ nodes[i].2, c < i) ∧
  (∀ c < nodes.length,
    ((nodes.zipIdx.filter fun p => c ∈ p.1.2).map Prod.snd).length ≤ 1) ∧
  (∀ i (hi : i < nodes.length), nodes[i].2.Nodup)
    ) := rfl

/-- Anti-monotone condition: every node is `⋀` (`0`), `⋁` (`1`), or a negative literal
`¬x_v` (`3 + 2 * v`). -/
@[expose] def IsAntiMonotoneFormula (nodes : List FormulaNode) : Prop :=
  ∀ nd ∈ nodes, nd.1 = 0 ∨ nd.1 = 1 ∨ (3 ≤ nd.1 ∧ (nd.1 - 3) % 2 = 0)

theorem IsAntiMonotoneFormula_eq (nodes : List FormulaNode) :
    IsAntiMonotoneFormula nodes =
      (∀ nd ∈ nodes, nd.1 = 0 ∨ nd.1 = 1 ∨ (3 ≤ nd.1 ∧ (nd.1 - 3) % 2 = 0)) := rfl

/-- An instance of **Weighted Formula Satisfiability** (`WeightedFormulaSAT`). -/
structure FormulaSATInstance where
  /-- Number of variables `n`. -/
  numVars : ℕ
  /-- Bottom-up Boolean formula nodes. -/
  nodes : List FormulaNode
  /-- Target Hamming weight `k`. -/
  weight : ℕ

/-- Binary encoding of `FormulaSATInstance`. -/
@[expose] def encFormulaSAT : FormulaSATInstance ↪ List Bool :=
  ⟨fun I => encPair encUnary (encPair (encList encFormulaNode) encNat)
      (I.numVars, (I.nodes, I.weight)),
    fun I₁ I₂ h => by
      have h' := (encPair encUnary (encPair (encList encFormulaNode) encNat)).injective h
      cases I₁; cases I₂
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      rfl⟩

/-- **Weighted Formula Satisfiability**: valid formula trees satisfied by a weight-`k`
assignment. -/
@[expose] def WeightedFormulaSAT : Set FormulaSATInstance :=
  {I | IsFormulaTree I.nodes ∧ ∃ x : Cslib.BitString I.numVars,
    Cslib.BitString.weight x = I.weight ∧ evalFormulaTree I.nodes (bitAssign x) = true}

theorem WeightedFormulaSAT_eq :
    WeightedFormulaSAT = (
  {I | IsFormulaTree I.nodes ∧ ∃ x : Cslib.BitString I.numVars,
    Cslib.BitString.weight x = I.weight ∧ evalFormulaTree I.nodes (bitAssign x) = true}
    ) := rfl

/-- **Weighted Anti-Monotone Formula Satisfiability**: valid anti-monotone formula trees
satisfied by a weight-`k` assignment. -/
@[expose] def WeightedAntiMonotoneSAT : Set FormulaSATInstance :=
  {I | IsFormulaTree I.nodes ∧ IsAntiMonotoneFormula I.nodes ∧
    ∃ x : Cslib.BitString I.numVars,
      Cslib.BitString.weight x = I.weight ∧ evalFormulaTree I.nodes (bitAssign x) = true}

theorem WeightedAntiMonotoneSAT_eq :
    WeightedAntiMonotoneSAT = (
  {I | IsFormulaTree I.nodes ∧ IsAntiMonotoneFormula I.nodes ∧
    ∃ x : Cslib.BitString I.numVars,
      Cslib.BitString.weight x = I.weight ∧ evalFormulaTree I.nodes (bitAssign x) = true}
    ) := rfl

/-- **The class `W[SAT]`**: the fpt-reduction closure of `WeightedFormulaSAT`. -/
@[expose] def WSAT {α : Type} (enc : α ↪ List Bool) (κ : α → ℕ) : Set (Set α) :=
  {A | FPTReducible enc encFormulaSAT κ FormulaSATInstance.weight A WeightedFormulaSAT}

/-- **`W[SAT]`-hardness**: every problem in `W[SAT]` fpt-reduces to `B`. -/
abbrev WSATHard {β : Type} (enc : β ↪ List Bool) (κ : β → ℕ) (B : Set β) : Prop :=
  FPTHard @WSAT enc κ B

theorem mem_WSAT {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {A : Set α} :
    A ∈ WSAT enc κ ↔
      FPTReducible enc encFormulaSAT κ FormulaSATInstance.weight A WeightedFormulaSAT :=
  Iff.rfl

theorem wSATHard_iff {β : Type} {enc : β ↪ List Bool} {κ : β → ℕ} {B : Set β} :
    WSATHard enc κ B ↔
      FPTReducible encFormulaSAT enc FormulaSATInstance.weight κ WeightedFormulaSAT B :=
  ⟨fun h => h _ _ _ (FPTReducible.refl _ _ _), fun h _ _ _ _ hA => hA.trans h⟩

theorem WeightedAntiMonotoneSAT_mem_WSAT :
    WeightedAntiMonotoneSAT ∈ WSAT encFormulaSAT FormulaSATInstance.weight := by
  let checkNode : FormulaNode → Bool := fun nd =>
    decide (nd.1 < 2) || (!decide (nd.1 < 3) && decide (((nd.1 - 3) &&& 1) < 1))
  let badInst : FormulaSATInstance := ⟨0, [(1, [])], 1⟩
  let f : FormulaSATInstance → FormulaSATInstance := fun I =>
    if I.nodes.all checkNode then I else badInst
  have hpoly : ComputableInPolyTime f encFormulaSAT encFormulaSAT := by
    have hnd : ComputableInPolyTime FormulaSATInstance.nodes encFormulaSAT
        (encList encFormulaNode) :=
      (ComputableInDegree.fst' (ComputableInDegree.snd' (ComputableInDegree.of_eq
        (f := fun I : FormulaSATInstance => (I.numVars, (I.nodes, I.weight)))
        (fun _ => rfl)))).computableInPolyTime
    have h1 : ComputableInPolyTime (fun nd : FormulaNode => nd.1) encFormulaNode encNat :=
      ComputableInPolyTime.fst _ _
    have hchk : ComputableInPolyTime checkNode encFormulaNode encBool := by
      have hlt2 := ComputableInPolyTime.binary_lt' h1
        (ComputableInPolyTime.const (encOut := encNat) 2)
      have hlt3 := ComputableInPolyTime.binary_lt' h1
        (ComputableInPolyTime.const (encOut := encNat) 3)
      have heven := ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.binary_and'
          (ComputableInPolyTime.binary_sub' h1 (ComputableInPolyTime.const (encOut := encNat) 3))
          (ComputableInPolyTime.const (encOut := encNat) 1))
        (ComputableInPolyTime.const (encOut := encNat) 1)
      have hnot3 : ComputableInPolyTime (fun nd : FormulaNode => !decide (nd.1 < 3))
          encFormulaNode encBool :=
        (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) (!·)).comp hlt3
      have hand := (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
        (encOut := encBool) (fun p : Bool × Bool => p.1 && p.2)).comp (hnot3.prod heven)
      exact (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
        (encOut := encBool) (fun p : Bool × Bool => p.1 || p.2)).comp (hlt2.prod hand)
    have hall : ComputableInPolyTime (fun I : FormulaSATInstance => I.nodes.all checkNode)
        encFormulaSAT encBool :=
      ComputableInPolyTime.allWith
        (test := fun p : Bool × FormulaNode => checkNode p.2)
        (hchk.comp (ComputableInPolyTime.snd encBool encFormulaNode))
        (ComputableInPolyTime.const (encOut := encBool) true) hnd
    exact ComputableInPolyTime.ite' hall .id' (.const badInst)
  refine FPTReducible.of_computableInPolyTime hpoly (h := fun k => k + 1)
    (fun I => by
      dsimp only [f, badInst]
      split_ifs
      · omega
      · change 1 ≤ I.weight + 1; omega) fun I => ?_
  dsimp only [f]
  have hmod2 : ∀ m : ℕ, (m &&& 1) = m % 2 := fun m => Nat.and_one_is_mod m
  have hall_iff : I.nodes.all checkNode = true ↔ IsAntiMonotoneFormula I.nodes := by
    simp only [List.all_eq_true, checkNode, hmod2, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt,
      IsAntiMonotoneFormula]
    refine forall_congr' fun nd => forall_congr' fun _ => ?_
    omega
  by_cases hanti : I.nodes.all checkNode = true
  · simp only [hanti, ↓reduceIte, WeightedAntiMonotoneSAT, WeightedFormulaSAT, Set.mem_ofPred_eq]
    have ha := hall_iff.1 hanti
    tauto
  · simp only [hanti, Bool.false_eq_true, ↓reduceIte, badInst, WeightedAntiMonotoneSAT,
      WeightedFormulaSAT, Set.mem_ofPred_eq]
    constructor
    · intro ⟨_, ha, _⟩; exact (hanti (hall_iff.2 ha)).elim
    · rintro ⟨_, x, hw, _⟩
      have h0 : Cslib.BitString.weight x ≤ 0 := by
        simpa using Cslib.BitString.weight_le x
      omega

end

end Papers.arxiv_2208_12543
