module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Argyrios Deligkas, Michail Fasoulakis,
   Evangelos Markakis, "A Polynomial-Time Algorithm for 1/3-Approximate Nash Equilibria in
   Bimatrix Games", arXiv:2204.11525, https://arxiv.org/abs/2204.11525. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11525.Algorithm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.GameTheory.Bimatrix.FNP
import Papers.arxiv_2204_11525.BitSizeBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import Mathlib.Tactic.Positivity

/-!
# Multi-Tape Turing-Machine Polynomial-Time Complexity & Main Theorems

This module proves genuine deterministic polynomial-time computability
(`Turing.MultiTapeTM.ComputableInPolyTime`) for every phase of the executable algorithm
constructed in `IntMatrix.lean`, `SaddleSolver.lean`, `SaddleBridge.lean`, `Descent.lean`, and
`Algorithm.lean`, and establishes the paper's headline polynomial-time theorems:

* `Papers.arxiv_2204_11525.runDescentPairs`, `Papers.arxiv_2204_11525.theorem_descent_phase`, and
  `Papers.arxiv_2204_11525.theorem_descent_phase_for`: Lemma 1 (`main.tex:206–208`) —
  polynomial-time Descent Phase producing a certified stationary profile and dual strategies.
* `Papers.arxiv_2204_11525.computableInPolyTime_computeApproxNash` &
  `Papers.arxiv_2204_11525.theorem_main_uniform`: uniform polynomial-time algorithm computing a
  `(1/3 + 1/(k + 1))`-approximate Nash equilibrium in `poly(|c|, k)` time.
* `Papers.arxiv_2204_11525.theorem_main`: Main Theorem (`main.tex:425–427`) — for every real
  `δ > 0`, there is a polynomial-time MultiTape Turing-machine computable function producing a
  `(1/3 + δ)`-approximate Nash equilibrium on every normalized bimatrix game.
* `Papers.arxiv_2204_11525.theorem_TS08`: Theorem 1 / TS08 (`main.tex:278–280`) — for every real
  `δ > 0`, polynomial-time computation of a `(0.3393 + δ)`-approximate Nash equilibrium.

All proofs rest strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_11525

open Cslib Cslib.GameTheory Turing.MultiTapeTM Mathlib.Tactic.Matrix
open scoped Cslib.GameTheory

/-! ### Private structure encodings and explicit `ComputableInPolyTime` combinators -/

private enc_structure encSaddleParam : SaddleParam where
  m : encUnary,
  n : encUnary,
  A : encIntTable,
  B : encIntTable,
  At : encIntTable,
  L : encIntBin,
  K : encIntBin,
  Ay : (encList encIntBin),
  By : (encList encIntBin),
  xA : (encList encIntBin),
  xB : (encList encIntBin),
  xAy : encIntBin,
  xBy : encIntBin,
  active : (encList encBool),
  a0 : encUnary

private enc_structure encSaddleState : SaddleState where
  R : (encList encIntBin),
  xCount : (encList encIntBin),
  yCount : (encList encIntBin),
  uSum : (encList encIntBin),
  valSum : encIntBin

private enc_structure encDescentState : DescentState where
  stopped : encBool,
  xNum : (encList encIntBin),
  yNum : (encList encIntBin),
  pNum : (encList encIntBin),
  qNum : (encList encIntBin)

private enc_structure encScaledStrat : ScaledStrat where
  vec : (encList encIntBin),
  den : encIntBin

section LocalPolyHelpers

variable {α : Type} {encIn : α ↪ List Bool}

private lemma poly_eq {β : Type} {encOut : β ↪ List Bool} {f g : α → β}
    (hf : ComputableInPolyTime f encIn encOut) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encIn encOut := by
  have heq : f = g := funext h
  rwa [← heq]

@[local fun_prop]
private lemma unary_eq_decide' {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decide (f x = g x)) encIn encBool :=
  poly_eq (ComputableInPolyTime.unary_beq hf hg) fun x => by
    by_cases h : f x = g x <;> simp [h]

@[local fun_prop]
private lemma intBin_natCast_unary' {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => (f x : ℤ)) encIn encIntBin :=
  ComputableInPolyTime.intBin_natCast_unary.comp hf

@[local fun_prop]
private lemma intBin_natCast' {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x => (f x : ℤ)) encIn encIntBin :=
  ComputableInPolyTime.intBin_natCast.comp hf

@[local fun_prop]
private lemma intBin_sum' {f : α → List ℤ}
    (hf : ComputableInPolyTime f encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => (f x).sum) encIn encIntBin :=
  ComputableInPolyTime.intBin_sum.comp hf

@[local fun_prop]
private lemma intBin_max' {f g : α → ℤ}
    (hf : ComputableInPolyTime f encIn encIntBin)
    (hg : ComputableInPolyTime g encIn encIntBin) :
    ComputableInPolyTime (fun x => max (f x) (g x)) encIn encIntBin :=
  poly_eq (ComputableInPolyTime.ite_decide (ComputableInPolyTime.intBin_le' hf hg) hg hf)
    fun x => (max_def (f x) (g x)).symm

@[local fun_prop]
private lemma rat_max' {f g : α → ℚ}
    (hf : ComputableInPolyTime f encIn encRat)
    (hg : ComputableInPolyTime g encIn encRat) :
    ComputableInPolyTime (fun x => max (f x) (g x)) encIn encRat :=
  poly_eq (ComputableInPolyTime.ite_decide (ComputableInPolyTime.rat_le' hf hg) hg hf)
    fun x => (max_def (f x) (g x)).symm

@[local fun_prop]
private lemma rat_min' {f g : α → ℚ}
    (hf : ComputableInPolyTime f encIn encRat)
    (hg : ComputableInPolyTime g encIn encRat) :
    ComputableInPolyTime (fun x => min (f x) (g x)) encIn encRat :=
  poly_eq (ComputableInPolyTime.ite_decide (ComputableInPolyTime.rat_le' hf hg) hf hg)
    fun x => (min_def (f x) (g x)).symm

@[local fun_prop]
private lemma and_decide' {P Q : α → Prop} [∀ x, Decidable (P x)] [∀ x, Decidable (Q x)]
    (hP : ComputableInPolyTime (fun x => decide (P x)) encIn encBool)
    (hQ : ComputableInPolyTime (fun x => decide (Q x)) encIn encBool) :
    ComputableInPolyTime (fun x => decide (P x ∧ Q x)) encIn encBool :=
  poly_eq (ComputableInPolyTime.bool_and' hP hQ) fun x => by
    by_cases h1 : P x <;> by_cases h2 : Q x <;> simp [h1, h2]

@[local fun_prop]
private lemma unary_sq' {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => f x ^ 2) encIn encUnary :=
  poly_eq (ComputableInPolyTime.unary_mul' hf hf) fun x => (pow_two (f x)).symm

@[local fun_prop]
private lemma intBin_sq' {f : α → ℤ}
    (hf : ComputableInPolyTime f encIn encIntBin) :
    ComputableInPolyTime (fun x => f x ^ 2) encIn encIntBin :=
  poly_eq (ComputableInPolyTime.intBin_mul' hf hf) fun x => (pow_two (f x)).symm

@[local fun_prop]
private lemma range' {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => List.range (f x)) encIn (encList encUnary) :=
  ComputableInPolyTime.range.comp hf

@[local fun_prop]
private lemma length_list' {β : Type} {encB : β ↪ List Bool} {f : α → List β}
    (hf : ComputableInPolyTime f encIn (encList encB)) :
    ComputableInPolyTime (fun x => (f x).length) encIn encUnary :=
  (ComputableInPolyTime.length_list encB).comp hf

@[local fun_prop]
private lemma listAppend' {β : Type} {encB : β ↪ List Bool} {f g : α → List β}
    (hf : ComputableInPolyTime f encIn (encList encB))
    (hg : ComputableInPolyTime g encIn (encList encB)) :
    ComputableInPolyTime (fun x => f x ++ g x) encIn (encList encB) :=
  (ComputableInPolyTime.listAppend encB).comp (hf.prod hg)

@[local fun_prop]
private lemma listDotProduct' {n : α → ℕ} {u v : α → List ℤ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hu : ComputableInPolyTime u encIn (encList encIntBin))
    (hv : ComputableInPolyTime v encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => ListMatrix.dotProduct (n x) (u x) (v x)) encIn encIntBin :=
  ComputableInPolyTime.listDotProduct.comp (hn.prod (hu.prod hv))

@[local fun_prop]
private lemma rat_num' {f : α → ℚ}
    (hf : ComputableInPolyTime f encIn encRat) :
    ComputableInPolyTime (fun x => (f x).num) encIn encIntBin :=
  ComputableInPolyTime.rat_num.comp hf

@[local fun_prop]
private lemma rat_den' {f : α → ℚ}
    (hf : ComputableInPolyTime f encIn encRat) :
    ComputableInPolyTime (fun x => (f x).den) encIn encNat :=
  ComputableInPolyTime.rat_den.comp hf

@[local fun_prop]
private lemma encList_getD' {β : Type} {encB : β ↪ List Bool} {l : α → List β}
    {i : α → ℕ} (d : β)
    (hl : ComputableInPolyTime l encIn (encList encB))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (l x).getD (i x) d) encIn encB :=
  ComputableInPolyTime.listGetDWithInput hl hi d

@[local fun_prop]
private lemma encList_take' {β : Type} {encB : β ↪ List Bool} {l : α → List β}
    {n : α → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encB))
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => (l x).take (n x)) encIn (encList encB) :=
  ComputableInPolyTime.listTakeWithInput hl hn

@[local fun_prop]
private lemma encList_drop' {β : Type} {encB : β ↪ List Bool} {l : α → List β}
    {n : α → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encB))
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => (l x).drop (n x)) encIn (encList encB) :=
  ComputableInPolyTime.listDropWithInput hl hn

@[local fun_prop]
private lemma bimatrix_rows' {f : α → BimatrixCode}
    (hf : ComputableInPolyTime f encIn encBimatrix) :
    ComputableInPolyTime (fun x => (f x).rows) encIn encUnary :=
  BimatrixCode.codeRows_polytime.comp hf

@[local fun_prop]
private lemma bimatrix_cols' {f : α → BimatrixCode}
    (hf : ComputableInPolyTime f encIn encBimatrix) :
    ComputableInPolyTime (fun x => (f x).cols) encIn encUnary :=
  BimatrixCode.codeCols_polytime.comp hf

@[local fun_prop]
private lemma bimatrix_clearScale' {f : α → BimatrixCode}
    (hf : ComputableInPolyTime f encIn encBimatrix) :
    ComputableInPolyTime (fun x => (f x).clearScale) encIn encIntBin :=
  BimatrixCode.clearScale_polytime.comp hf

end LocalPolyHelpers

/-! ### Part 1: Polynomial-time certificates for `IntMatrix` primitives -/

section IntMatrixPolyTime

private lemma poly_isNormalizedB :
    ComputableInPolyTime isNormalizedB encBimatrix encBool := by
  have hrow : ComputableInPolyTime
      (fun r : List ℚ => r.all fun q => decide (0 ≤ q) && decide (q ≤ 1))
      (encList encRat) encBool :=
    ComputableInPolyTime.allWithInput ComputableInPolyTime.id' (by fun_prop)
  have hmatA : ComputableInPolyTime
      (fun c : BimatrixCode => c.matA.all fun r => r.all fun q =>
        decide (0 ≤ q) && decide (q ≤ 1))
      encBimatrix encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop)
      (hrow.comp (ComputableInPolyTime.snd encBimatrix (encList encRat)))
  have hmatB : ComputableInPolyTime
      (fun c : BimatrixCode => c.matB.all fun r => r.all fun q =>
        decide (0 ≤ q) && decide (q ≤ 1))
      encBimatrix encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop)
      (hrow.comp (ComputableInPolyTime.snd encBimatrix (encList encRat)))
  exact poly_eq (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' BimatrixCode.wellFormedB_polytime hmatA) hmatB)
    fun c => (isNormalizedB_eq c).symm

private lemma poly_isNormalizedB' {α : Type} {encIn : α ↪ List Bool} {c : α → BimatrixCode}
    (hc : ComputableInPolyTime c encIn encBimatrix) :
    ComputableInPolyTime (fun x => isNormalizedB (c x)) encIn encBool :=
  poly_isNormalizedB.comp hc

private lemma poly_clearMatA :
    ComputableInPolyTime clearMatA encBimatrix encIntTable := by
  refine poly_eq ?_ fun c => (clearMatA_eq c).symm
  exact ComputableInPolyTime.mapWithInput (by fun_prop)
    (ComputableInPolyTime.mapWithInput (by fun_prop)
      (BimatrixCode.scaledEntry_polytime (by fun_prop) (by fun_prop)))

private lemma poly_clearMatA' {α : Type} {encIn : α ↪ List Bool} {c : α → BimatrixCode}
    (hc : ComputableInPolyTime c encIn encBimatrix) :
    ComputableInPolyTime (fun x => clearMatA (c x)) encIn encIntTable :=
  poly_clearMatA.comp hc

private lemma poly_clearMatB :
    ComputableInPolyTime clearMatB encBimatrix encIntTable := by
  refine poly_eq ?_ fun c => (clearMatB_eq c).symm
  exact ComputableInPolyTime.mapWithInput (by fun_prop)
    (ComputableInPolyTime.mapWithInput (by fun_prop)
      (BimatrixCode.scaledEntry_polytime (by fun_prop) (by fun_prop)))

private lemma poly_clearMatB' {α : Type} {encIn : α ↪ List Bool} {c : α → BimatrixCode}
    (hc : ComputableInPolyTime c encIn encBimatrix) :
    ComputableInPolyTime (fun x => clearMatB (c x)) encIn encIntTable :=
  poly_clearMatB.comp hc

private lemma poly_transposeInt' {α : Type} {encIn : α ↪ List Bool}
    {m n : α → ℕ} {M : α → List (List ℤ)}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hM : ComputableInPolyTime M encIn encIntTable) :
    ComputableInPolyTime (fun x => transposeInt (m x) (n x) (M x)) encIn encIntTable := by
  refine poly_eq ?_ fun x => (transposeInt_eq (m x) (n x) (M x)).symm
  exact computableInPolyTime_tabulateTable hn hm (by fun_prop)

private lemma poly_matVecInt' {α : Type} {encIn : α ↪ List Bool}
    {m n : α → ℕ} {M : α → List (List ℤ)} {v : α → List ℤ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hM : ComputableInPolyTime M encIn encIntTable)
    (hv : ComputableInPolyTime v encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => matVecInt (m x) (n x) (M x) (v x))
      encIn (encList encIntBin) := by
  refine poly_eq ?_ fun x => (matVecInt_eq (m x) (n x) (M x) (v x)).symm
  exact ComputableInPolyTime.mapWith
    (encP := encPair (encPair encUnary encIntTable) (encList encIntBin))
    (f := fun q => ListMatrix.dotProduct q.1.1.1 (q.1.1.2.getD q.2 []) q.1.2)
    (by fun_prop) ((hn.prod hM).prod hv) (range' hm)

private lemma poly_matBilinInt' {α : Type} {encIn : α ↪ List Bool}
    {m n : α → ℕ} {M : α → List (List ℤ)} {u v : α → List ℤ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hM : ComputableInPolyTime M encIn encIntTable)
    (hu : ComputableInPolyTime u encIn (encList encIntBin))
    (hv : ComputableInPolyTime v encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => matBilinInt (m x) (n x) (M x) (u x) (v x))
      encIn encIntBin :=
  poly_eq (listDotProduct' hm hu (poly_matVecInt' hm hn hM hv))
    fun x => (matBilinInt_eq (m x) (n x) (M x) (u x) (v x)).symm

private lemma foldl_choose_idx_le (step : ℕ → ℕ → ℕ)
    (hstep : ∀ best i, step best i = i ∨ step best i = best)
    (l : List ℕ) (init : ℕ) (bound : ℕ) (hinit : init ≤ bound)
    (hl : ∀ i ∈ l, i ≤ bound) :
    l.foldl step init ≤ bound := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a ls ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun i hi => hl i (List.mem_cons_of_mem a hi))
    rcases hstep init a with h | h
    · rw [h]; exact hl a List.mem_cons_self
    · rw [h]; exact hinit

private lemma poly_argminIdx :
    ComputableInPolyTime argminIdx (encList encIntBin) encUnary := by
  refine poly_eq ?_ fun l => (argminIdx_eq l).symm
  refine ComputableInPolyTime.foldlWith (encP := encList encIntBin) (encA := encUnary)
    (encB := encUnary) (encL := encList encUnary)
    ComputableInPolyTime.id' (by fun_prop) (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop) (by fun_prop))
    (B := fun l => (encList encIntBin l).length) PolyBounded.self ?_
  intro l i _
  simp only [encUnary_apply, List.length_replicate]
  have hle : ((List.range l.length).take i).foldl
      (fun best idx => if l.getD idx 0 < l.getD best 0 then idx else best) 0 ≤ l.length := by
    refine foldl_choose_idx_le _ (fun best idx => by split_ifs <;> simp) _ 0 l.length
      (Nat.zero_le _) fun a ha => ?_
    have hmem := List.mem_of_mem_take ha
    rw [List.mem_range] at hmem
    exact hmem.le
  exact hle.trans (SizedListEncoding.length_le (encA := encIntBin) (encL := encList encIntBin) l)

private lemma poly_argminIdx' {α : Type} {encIn : α ↪ List Bool} {l : α → List ℤ}
    (hl : ComputableInPolyTime l encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => argminIdx (l x)) encIn encUnary :=
  poly_argminIdx.comp hl

private lemma poly_argmaxIdx :
    ComputableInPolyTime argmaxIdx (encList encIntBin) encUnary := by
  refine poly_eq ?_ fun l => (argmaxIdx_eq l).symm
  refine ComputableInPolyTime.foldlWith (encP := encList encIntBin) (encA := encUnary)
    (encB := encUnary) (encL := encList encUnary)
    ComputableInPolyTime.id' (by fun_prop) (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop) (by fun_prop))
    (B := fun l => (encList encIntBin l).length) PolyBounded.self ?_
  intro l i _
  simp only [encUnary_apply, List.length_replicate]
  have hle : ((List.range l.length).take i).foldl
      (fun best idx => if l.getD best 0 < l.getD idx 0 then idx else best) 0 ≤ l.length := by
    refine foldl_choose_idx_le _ (fun best idx => by split_ifs <;> simp) _ 0 l.length
      (Nat.zero_le _) fun a ha => ?_
    have hmem := List.mem_of_mem_take ha
    rw [List.mem_range] at hmem
    exact hmem.le
  exact hle.trans (SizedListEncoding.length_le (encA := encIntBin) (encL := encList encIntBin) l)

private lemma poly_argmaxIdx' {α : Type} {encIn : α ↪ List Bool} {l : α → List ℤ}
    (hl : ComputableInPolyTime l encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => argmaxIdx (l x)) encIn encUnary :=
  poly_argmaxIdx.comp hl

private lemma poly_maxListInt' {α : Type} {encIn : α ↪ List Bool} {l : α → List ℤ}
    (hl : ComputableInPolyTime l encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => maxListInt (l x)) encIn encIntBin :=
  poly_eq (encList_getD' 0 hl (poly_argmaxIdx' hl)) fun x => (maxListInt_eq (l x)).symm

private lemma poly_unitVec' {α : Type} {encIn : α ↪ List Bool} {len idx : α → ℕ}
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun x => unitVec (len x) (idx x)) encIn (encList encIntBin) := by
  refine poly_eq ?_ fun x => (unitVec_eq (len x) (idx x)).symm
  exact ComputableInPolyTime.mapWith (encP := encUnary)
    (f := fun q => if q.2 = q.1 then (1 : ℤ) else 0)
    (ComputableInPolyTime.ite_decide (by fun_prop)
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0))
    hidx (range' hlen)

end IntMatrixPolyTime

/-! ### Part 2: Unconditional polynomial-time certificate for `solveSaddleInt` -/

section SaddlePolyTime

private lemma poly_saddlePhi' {α : Type} {encIn : α ↪ List Bool}
    {P : α → SaddleParam} {k l a : α → ℕ}
    (hP : ComputableInPolyTime P encIn encSaddleParam)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hl : ComputableInPolyTime l encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime (fun x => saddlePhi (P x) (k x) (l x) (a x)) encIn encIntBin := by
  refine poly_eq ?_ fun x => (saddlePhi_eq (P x) (k x) (l x) (a x)).symm
  exact ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop) (by fun_prop)

private lemma poly_saddleDualDist' {α : Type} {encIn : α ↪ List Bool}
    {P : α → SaddleParam} {R : α → List ℤ}
    (hP : ComputableInPolyTime P encIn encSaddleParam)
    (hR : ComputableInPolyTime R encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => saddleDualDist (P x) (R x)) encIn (encList encIntBin) := by
  refine poly_eq ?_ fun x => (saddleDualDist_eq (P x) (R x)).symm
  have hN : ComputableInPolyTime (fun x => (P x).m + (P x).n) encIn encUnary := by fun_prop
  have hRpos : ComputableInPolyTime
      (fun x => (List.range ((P x).m + (P x).n)).map fun a =>
        if (P x).active.getD a false then max ((R x).getD a 0) 0 else 0)
      encIn (encList encIntBin) :=
    ComputableInPolyTime.mapWith (encP := encPair (encList encBool) (encList encIntBin))
      (f := fun q => if q.1.1.getD q.2 false then max (q.1.2.getD q.2 0) 0 else 0)
      (ComputableInPolyTime.ite' (by fun_prop)
        (intBin_max' (encList_getD' 0 (by fun_prop) (by fun_prop)) (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.const 0))
      ((encSaddleParam_active_polyTime hP).prod hR) (range' hN)
  have hPsum := intBin_sum' hRpos
  have hK := encSaddleParam_K_polyTime hP
  have ha0 := encSaddleParam_a0_polyTime hP
  have hbr1 : ComputableInPolyTime
      (fun x => (List.range ((P x).m + (P x).n)).map fun a =>
        if a = (P x).a0 then (P x).K else 0)
      encIn (encList encIntBin) :=
    ComputableInPolyTime.mapWith (encP := encPair encUnary encIntBin)
      (f := fun q => if q.2 = q.1.1 then q.1.2 else 0)
      (ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop) (ComputableInPolyTime.const 0))
      (ha0.prod hK) (range' hN)
  have hq : ComputableInPolyTime
      (fun x => ((List.range ((P x).m + (P x).n)).map fun a =>
        if (P x).active.getD a false then max ((R x).getD a 0) 0 else 0).map fun r =>
          ((P x).K * r) / ((List.range ((P x).m + (P x).n)).map fun a =>
            if (P x).active.getD a false then max ((R x).getD a 0) 0 else 0).sum)
      encIn (encList encIntBin) :=
    ComputableInPolyTime.mapWith (encP := encPair encIntBin encIntBin)
      (f := fun q => (q.1.1 * q.2) / q.1.2) (by fun_prop) (hK.prod hPsum) hRpos
  have hrem := ComputableInPolyTime.intBin_sub' hK (intBin_sum' hq)
  have hbr2 : ComputableInPolyTime
      (fun x =>
        let q := ((List.range ((P x).m + (P x).n)).map fun a =>
          if (P x).active.getD a false then max ((R x).getD a 0) 0 else 0).map fun r =>
            ((P x).K * r) / ((List.range ((P x).m + (P x).n)).map fun a =>
              if (P x).active.getD a false then max ((R x).getD a 0) 0 else 0).sum
        let rem := (P x).K - q.sum
        (List.range ((P x).m + (P x).n)).map fun a =>
          if a = (P x).a0 then q.getD a 0 + rem else q.getD a 0)
      encIn (encList encIntBin) :=
    ComputableInPolyTime.mapWith (encP := encPair (encPair encUnary (encList encIntBin)) encIntBin)
      (f := fun q => if q.2 = q.1.1.1 then q.1.1.2.getD q.2 0 + q.1.2 else q.1.1.2.getD q.2 0)
      (ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop) (by fun_prop))
      ((ha0.prod hq).prod hrem) (range' hN)
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.intBin_le' hPsum (ComputableInPolyTime.const 0)) hbr1 hbr2

private lemma poly_saddleRowScores' {α : Type} {encIn : α ↪ List Bool}
    {P : α → SaddleParam} {u : α → List ℤ}
    (hP : ComputableInPolyTime P encIn encSaddleParam)
    (hu : ComputableInPolyTime u encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => saddleRowScores (P x) (u x)) encIn (encList encIntBin) := by
  have hm := encSaddleParam_m_polyTime hP
  have huI := encList_take' hu hm
  have huJ := encList_drop' hu hm
  have hsI := intBin_sum' huI
  have hsJ := intBin_sum' huJ
  let encP := encPair (encPair (encPair encSaddleParam (encList encIntBin)) encIntBin) encIntBin
  have hid : ComputableInPolyTime (id : ((((SaddleParam × List ℤ) × ℤ) × ℤ) × ℕ) → _)
      (encPair encP encUnary) (encPair encP encUnary) := ComputableInPolyTime.id'
  have hq1 := hid.fst'
  have hq11 := hq1.fst'
  have hq111 := hq11.fst'
  have hqP := hq111.fst'
  have hquJ := hq111.snd'
  have hqsI := hq11.snd'
  have hqsJ := hq1.snd'
  have hqk := hid.snd'
  have hL := encSaddleParam_L_polyTime hqP
  have hf := ComputableInPolyTime.intBin_sub'
    (ComputableInPolyTime.intBin_sub'
      (ComputableInPolyTime.intBin_mul'
        (ComputableInPolyTime.intBin_mul' hL hL)
        (listDotProduct' (encSaddleParam_n_polyTime hqP)
          (encList_getD' [] (encSaddleParam_B_polyTime hqP) hqk) hquJ))
      (ComputableInPolyTime.intBin_mul'
        (ComputableInPolyTime.intBin_mul' hL hqsI)
        (encList_getD' 0 (encSaddleParam_Ay_polyTime hqP) hqk)))
    (ComputableInPolyTime.intBin_mul'
      (ComputableInPolyTime.intBin_mul' hL hqsJ)
      (encList_getD' 0 (encSaddleParam_By_polyTime hqP) hqk))
  refine poly_eq (ComputableInPolyTime.mapWith (encP := encP) hf
    (((hP.prod huJ).prod hsI).prod hsJ) (range' hm)) fun x => ?_
  exact (saddleRowScores_eq (P x) (u x)).symm

private lemma poly_saddleColScores' {α : Type} {encIn : α ↪ List Bool}
    {P : α → SaddleParam} {u : α → List ℤ}
    (hP : ComputableInPolyTime P encIn encSaddleParam)
    (hu : ComputableInPolyTime u encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => saddleColScores (P x) (u x)) encIn (encList encIntBin) := by
  have hm := encSaddleParam_m_polyTime hP
  have hn := encSaddleParam_n_polyTime hP
  have huI := encList_take' hu hm
  have huJ := encList_drop' hu hm
  have hsI := intBin_sum' huI
  have hsJ := intBin_sum' huJ
  let encP := encPair (encPair (encPair encSaddleParam (encList encIntBin)) encIntBin) encIntBin
  have hid : ComputableInPolyTime (id : ((((SaddleParam × List ℤ) × ℤ) × ℤ) × ℕ) → _)
      (encPair encP encUnary) (encPair encP encUnary) := ComputableInPolyTime.id'
  have hq1 := hid.fst'
  have hq11 := hq1.fst'
  have hq111 := hq11.fst'
  have hqP := hq111.fst'
  have hquI := hq111.snd'
  have hqsI := hq11.snd'
  have hqsJ := hq1.snd'
  have hql := hid.snd'
  have hL := encSaddleParam_L_polyTime hqP
  have hf := ComputableInPolyTime.intBin_sub'
    (ComputableInPolyTime.intBin_sub'
      (ComputableInPolyTime.intBin_mul'
        (ComputableInPolyTime.intBin_mul' hL hL)
        (listDotProduct' (encSaddleParam_m_polyTime hqP)
          (encList_getD' [] (encSaddleParam_At_polyTime hqP) hql) hquI))
      (ComputableInPolyTime.intBin_mul'
        (ComputableInPolyTime.intBin_mul' hL hqsI)
        (encList_getD' 0 (encSaddleParam_xA_polyTime hqP) hql)))
    (ComputableInPolyTime.intBin_mul'
      (ComputableInPolyTime.intBin_mul' hL hqsJ)
      (encList_getD' 0 (encSaddleParam_xB_polyTime hqP) hql))
  refine poly_eq (ComputableInPolyTime.mapWith (encP := encP) hf
    (((hP.prod huI).prod hsI).prod hsJ) (range' hn)) fun x => ?_
  exact (saddleColScores_eq (P x) (u x)).symm

private lemma poly_saddleStep :
    ComputableInPolyTime (fun p : SaddleParam × SaddleState => saddleStep p.1 p.2)
      (encPair encSaddleParam encSaddleState) encSaddleState := by
  have hP : ComputableInPolyTime (fun p : SaddleParam × SaddleState => p.1)
      (encPair encSaddleParam encSaddleState) encSaddleParam := by fun_prop
  have hst : ComputableInPolyTime (fun p : SaddleParam × SaddleState => p.2)
      (encPair encSaddleParam encSaddleState) encSaddleState := by fun_prop
  have hm := encSaddleParam_m_polyTime hP
  have hn := encSaddleParam_n_polyTime hP
  have hN := ComputableInPolyTime.unary_add' hm hn
  have hR := encSaddleState_R_polyTime hst
  have hxC := encSaddleState_xCount_polyTime hst
  have hyC := encSaddleState_yCount_polyTime hst
  have huS := encSaddleState_uSum_polyTime hst
  have hvS := encSaddleState_valSum_polyTime hst
  have hu := poly_saddleDualDist' hP hR
  have hsI := intBin_sum' (encList_take' hu hm)
  have hsJ := intBin_sum' (encList_drop' hu hm)
  have hrS := poly_saddleRowScores' hP hu
  have hcS := poly_saddleColScores' hP hu
  have hkt := poly_argminIdx' hrS
  have hlt := poly_argminIdx' hcS
  have hvt := ComputableInPolyTime.intBin_add'
    (ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_add' (encList_getD' 0 hrS hkt) (encList_getD' 0 hcS hlt))
      (ComputableInPolyTime.intBin_mul' hsI (encSaddleParam_xAy_polyTime hP)))
    (ComputableInPolyTime.intBin_mul' hsJ (encSaddleParam_xBy_polyTime hP))
  have hR' := ComputableInPolyTime.mapWith
    (encP := encPair (encPair (encPair (encPair encSaddleParam (encList encIntBin)) encUnary)
      encUnary) encIntBin)
    (f := fun q =>
      if q.1.1.1.1.1.active.getD q.2 false then
        q.1.1.1.1.2.getD q.2 0 +
          (q.1.1.1.1.1.K * saddlePhi q.1.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 - q.1.2)
      else 0)
    (ComputableInPolyTime.ite' (by fun_prop)
      (ComputableInPolyTime.intBin_add' (by fun_prop)
        (ComputableInPolyTime.intBin_sub'
          (ComputableInPolyTime.intBin_mul' (by fun_prop)
            (poly_saddlePhi' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
          (by fun_prop)))
      (ComputableInPolyTime.const 0))
    ((((hP.prod hR).prod hkt).prod hlt).prod hvt) (range' hN)
  have hx' := ComputableInPolyTime.mapWith
    (encP := encPair (encList encIntBin) encUnary)
    (f := fun q => q.1.1.getD q.2 0 + if q.2 = q.1.2 then 1 else 0)
    (ComputableInPolyTime.intBin_add' (by fun_prop)
      (ComputableInPolyTime.ite_decide (by fun_prop)
        (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)))
    (hxC.prod hkt) (range' hm)
  have hy' := ComputableInPolyTime.mapWith
    (encP := encPair (encList encIntBin) encUnary)
    (f := fun q => q.1.1.getD q.2 0 + if q.2 = q.1.2 then 1 else 0)
    (ComputableInPolyTime.intBin_add' (by fun_prop)
      (ComputableInPolyTime.ite_decide (by fun_prop)
        (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)))
    (hyC.prod hlt) (range' hn)
  have hu' := ComputableInPolyTime.mapWith
    (encP := encPair (encList encIntBin) (encList encIntBin))
    (f := fun q => q.1.1.getD q.2 0 + q.1.2.getD q.2 0)
    (by fun_prop) (huS.prod hu) (range' hN)
  exact poly_eq
    (encSaddleState_mk_polyTime hR' hx' hy' hu' (ComputableInPolyTime.intBin_add' hvS hvt))
    fun p => (saddleStep_eq p.1 p.2).symm

private lemma poly_saddleInit :
    ComputableInPolyTime saddleInit encSaddleParam encSaddleState := by
  refine poly_eq ?_ fun P => (saddleInit_eq P).symm
  exact encSaddleState_mk_polyTime
    (ComputableInPolyTime.replicate (by fun_prop) (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.replicate (by fun_prop) (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.replicate (by fun_prop) (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.replicate (by fun_prop) (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const 0)

private lemma saddleParam_entrySizeLe_enc (P : SaddleParam) :
    P.EntrySizeLe (encSaddleParam P).length where
  hm := by simpa [encUnary_apply] using encSaddleParam_m_length_le P
  hn := by simpa [encUnary_apply] using encSaddleParam_n_length_le P
  hL := by have := encSaddleParam_L_length_le P; rw [length_encIntBin] at this; omega
  hK := by have := encSaddleParam_K_length_le P; rw [length_encIntBin] at this; omega
  hxAy := by have := encSaddleParam_xAy_length_le P; rw [length_encIntBin] at this; omega
  hxBy := by have := encSaddleParam_xBy_length_le P; rw [length_encIntBin] at this; omega
  hA i j := (size_rowEntry_encIntTable_le P.A i j).trans (encSaddleParam_A_length_le P)
  hB i j := (size_rowEntry_encIntTable_le P.B i j).trans (encSaddleParam_B_length_le P)
  hAt i j := (size_rowEntry_encIntTable_le P.At i j).trans (encSaddleParam_At_length_le P)
  hAy i := (size_getD_encList_le P.Ay i).trans (encSaddleParam_Ay_length_le P)
  hBy i := (size_getD_encList_le P.By i).trans (encSaddleParam_By_length_le P)
  hxA j := (size_getD_encList_le P.xA j).trans (encSaddleParam_xA_length_le P)
  hxB j := (size_getD_encList_le P.xB j).trans (encSaddleParam_xB_length_le P)

private lemma length_encSaddleState_le (st : SaddleState) {L B : ℕ}
    (hR_l : st.R.length ≤ L) (hx_l : st.xCount.length ≤ L)
    (hy_l : st.yCount.length ≤ L) (hu_l : st.uSum.length ≤ L)
    (hR_s : ∀ z ∈ st.R, z.natAbs.size ≤ B)
    (hx_s : ∀ z ∈ st.xCount, z.natAbs.size ≤ B)
    (hy_s : ∀ z ∈ st.yCount, z.natAbs.size ≤ B)
    (hu_s : ∀ z ∈ st.uSum, z.natAbs.size ≤ B)
    (hv_s : st.valSum.natAbs.size ≤ B) :
    (encSaddleState st).length ≤ 16 * (L * (2 * (B + 1) + 1) + (B + 1) + 1) := by
  have hL_le : ∀ l : List ℤ, l.length ≤ L → (∀ z ∈ l, z.natAbs.size ≤ B) →
      (encList encIntBin l).length ≤ L * (2 * (B + 1) + 1) := fun l hl hs => by
    have h1 := length_encList_le encIntBin l (b := B + 1) fun z hz => by
      rw [length_encIntBin]; exact Nat.add_le_add_right (hs z hz) 1
    exact h1.trans (Nat.mul_le_mul_right _ hl)
  have h1 := hL_le st.R hR_l hR_s
  have h2 := hL_le st.xCount hx_l hx_s
  have h3 := hL_le st.yCount hy_l hy_s
  have h4 := hL_le st.uSum hu_l hu_s
  have h5 : (encIntBin st.valSum).length ≤ B + 1 := by
    rw [length_encIntBin]; exact Nat.add_le_add_right hv_s 1
  simp only [encSaddleState_apply, encSaddleStateFields, length_encPair]
  omega

private lemma poly_solveSaddleInt :
    ComputableInPolyTime (fun p : SaddleParam × ℕ => solveSaddleInt p.1 p.2)
      (encPair encSaddleParam encUnary) encSaddleState := by
  refine poly_eq ?_ fun p => (solveSaddleInt_eq p.1 p.2).symm
  refine ComputableInPolyTime.iterateWith
    (encPar := encSaddleParam) (encState := encSaddleState)
    (par := Prod.fst) (count := Prod.snd) (init := fun p => saddleInit p.1) (step := saddleStep)
    (by fun_prop) (by fun_prop) (poly_saddleInit.comp (by fun_prop)) poly_saddleStep
    (bound := fun p =>
      let N := (encPair encSaddleParam encUnary p).length
      16 * ((2 * N) * (2 * (8 * N + 12 + 1) + 1) + (8 * N + 12 + 1) + 1)) ?_ ?_
  · refine PolyBounded.of_polynomiallyBounded (fun p => (encPair encSaddleParam encUnary p).length)
      (bound := fun N => 16 * ((2 * N) * (2 * (8 * N + 12 + 1) + 1) + (8 * N + 12 + 1) + 1)) ?_
    fun_prop
  · intro p i hi
    set N := (encPair encSaddleParam encUnary p).length
    have hM : (encSaddleParam p.1).length ≤ N := by simp only [N, length_encPair]; omega
    have hT : p.2 ≤ N := by
      simp only [N, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hE := saddleParam_entrySizeLe_enc p.1
    have hm : p.1.m ≤ N := hE.hm.trans hM
    have hn : p.1.n ≤ N := hE.hn.trans hM
    obtain ⟨hRl, hxl, hyl, hul, hRs, hxs, hys, hus, hvs⟩ := saddleStep_size_invariant hE i
    dsimp only
    exact length_encSaddleState_le _ (L := 2 * N) (B := 8 * N + 12)
      (by omega) (by omega) (by omega) (by omega)
      (fun z hz => (hRs z hz).trans (by omega))
      (fun z hz => (hxs z hz).trans (by omega))
      (fun z hz => (hys z hz).trans (by omega))
      (fun z hz => (hus z hz).trans (by omega))
      (hvs.trans (by omega))

private lemma poly_solveSaddleInt' {α : Type} {encIn : α ↪ List Bool}
    {P : α → SaddleParam} {T : α → ℕ}
    (hP : ComputableInPolyTime P encIn encSaddleParam)
    (hT : ComputableInPolyTime T encIn encUnary) :
    ComputableInPolyTime (fun x => solveSaddleInt (P x) (T x)) encIn encSaddleState :=
  poly_solveSaddleInt.comp' (hP.prod hT)

end SaddlePolyTime

/-! ### Part 3: Polynomial-time certificates for `SaddleBridge` and `Descent` -/

section DescentPolyTime

private lemma poly_mkSaddleParam' {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {s : α → ℕ} {L K : α → ℤ} {xNum yNum : α → List ℤ}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hL : ComputableInPolyTime L encIn encIntBin)
    (hK : ComputableInPolyTime K encIn encIntBin)
    (hx : ComputableInPolyTime xNum encIn (encList encIntBin))
    (hy : ComputableInPolyTime yNum encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => mkSaddleParam (c x) (s x) (L x) (K x) (xNum x) (yNum x))
      encIn encSaddleParam := by
  refine poly_eq ?_ fun x => (mkSaddleParam_eq (c x) (s x) (L x) (K x) (xNum x) (yNum x)).symm
  have hm := bimatrix_rows' hc
  have hn := bimatrix_cols' hc
  have hD := bimatrix_clearScale' hc
  have hS := ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.intBin_mul' hD hL) hL
  have hA := poly_clearMatA' hc
  have hB := poly_clearMatB' hc
  have hAt := poly_transposeInt' hm hn hA
  have hBt := poly_transposeInt' hm hn hB
  have hAy := poly_matVecInt' hm hn hA hy
  have hBy := poly_matVecInt' hm hn hB hy
  have hxA := poly_matVecInt' hn hm hAt hx
  have hxB := poly_matVecInt' hn hm hBt hx
  have hxAy := listDotProduct' hm hx hAy
  have hxBy := listDotProduct' hn hy hxB
  have hiMax := poly_argmaxIdx' hAy
  have hjMax := poly_argmaxIdx' hxB
  have hregR := ComputableInPolyTime.intBin_sub'
    (ComputableInPolyTime.intBin_mul' hL (encList_getD' 0 hAy hiMax)) hxAy
  have hregC := ComputableInPolyTime.intBin_sub'
    (ComputableInPolyTime.intBin_mul' hL (encList_getD' 0 hxB hjMax)) hxBy
  have hgInt := intBin_max' hregR hregC
  have hactI := ComputableInPolyTime.mapWith
    (encP := encPair (encPair (encPair (encPair (encPair encUnary encIntBin) encIntBin)
      encIntBin) (encList encIntBin)) encIntBin)
    (f := fun q =>
      decide (12 * (q.1.1.1.1.1.1 : ℤ) * q.1.1.1.1.1.2 - q.1.1.1.1.2 ≤
        12 * (q.1.1.1.1.1.1 : ℤ) * (q.1.1.1.2 * q.1.1.2.getD q.2 0 - q.1.2)))
    (by fun_prop) (((((hs.prod hgInt).prod hS).prod hL).prod hAy).prod hxAy) (range' hm)
  have hactJ := ComputableInPolyTime.mapWith
    (encP := encPair (encPair (encPair (encPair (encPair encUnary encIntBin) encIntBin)
      encIntBin) (encList encIntBin)) encIntBin)
    (f := fun q =>
      decide (12 * (q.1.1.1.1.1.1 : ℤ) * q.1.1.1.1.1.2 - q.1.1.1.1.2 ≤
        12 * (q.1.1.1.1.1.1 : ℤ) * (q.1.1.1.2 * q.1.1.2.getD q.2 0 - q.1.2)))
    (by fun_prop) (((((hs.prod hgInt).prod hS).prod hL).prod hxB).prod hxBy) (range' hn)
  have ha0 := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.intBin_le' hregC hregR) hiMax (ComputableInPolyTime.unary_add' hm hjMax)
  exact encSaddleParam_mk_polyTime hm hn hA hB hAt hL hK hAy hBy hxA hxB hxAy hxBy
    (listAppend' hactI hactJ) ha0

private lemma poly_gridMaxRegretInt' {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {L : α → ℤ} {xNum yNum : α → List ℤ}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (hL : ComputableInPolyTime L encIn encIntBin)
    (hx : ComputableInPolyTime xNum encIn (encList encIntBin))
    (hy : ComputableInPolyTime yNum encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => gridMaxRegretInt (c x) (L x) (xNum x) (yNum x))
      encIn encIntBin := by
  refine poly_eq ?_ fun x => (gridMaxRegretInt_eq (c x) (L x) (xNum x) (yNum x)).symm
  have hm := bimatrix_rows' hc
  have hn := bimatrix_cols' hc
  have hAy := poly_matVecInt' hm hn (poly_clearMatA' hc) hy
  have hxB := poly_matVecInt' hn hm (poly_transposeInt' hm hn (poly_clearMatB' hc)) hx
  have hxAy := listDotProduct' hm hx hAy
  have hxBy := listDotProduct' hn hy hxB
  have hregR := ComputableInPolyTime.intBin_sub'
    (ComputableInPolyTime.intBin_mul' hL (poly_maxListInt' hAy)) hxAy
  have hregC := ComputableInPolyTime.intBin_sub'
    (ComputableInPolyTime.intBin_mul' hL (poly_maxListInt' hxB)) hxBy
  exact intBin_max' hregR hregC

private lemma poly_descentGridL' {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {s : α → ℕ}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun x => descentGridL (c x) (s x)) encIn encIntBin := by
  refine poly_eq ?_ fun x => (descentGridL_eq (c x) (s x)).symm; fun_prop

private lemma poly_descentStepE' {α : Type} {encIn : α ↪ List Bool} {s : α → ℕ}
    (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun x => descentStepE (s x)) encIn encIntBin := by
  refine poly_eq ?_ fun x => (descentStepE_eq (s x)).symm; fun_prop

private lemma poly_saddleRoundsT' {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {s : α → ℕ}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun x => saddleRoundsT (c x) (s x)) encIn encUnary := by
  refine poly_eq ?_ fun x => (saddleRoundsT_eq (c x) (s x)).symm; fun_prop

private lemma poly_saddleGridK' {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {s : α → ℕ}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun x => saddleGridK (c x) (s x)) encIn encIntBin := by
  refine poly_eq ?_ fun x => (saddleGridK_eq (c x) (s x)).symm
  exact ComputableInPolyTime.intBin_mul'
    (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 2)
      (intBin_natCast_unary' (ComputableInPolyTime.unary_add'
        (bimatrix_rows' hc) (bimatrix_cols' hc))))
    (intBin_natCast_unary' (poly_saddleRoundsT' hc hs))

private lemma poly_descentIters' {α : Type} {encIn : α ↪ List Bool} {s : α → ℕ}
    (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun x => descentIters (s x)) encIn encUnary := by
  refine poly_eq ?_ fun x => (descentIters_eq (s x)).symm; fun_prop

private lemma poly_roundStep' {α : Type} {encIn : α ↪ List Bool}
    {len : α → ℕ} {L E T : α → ℤ} {xNum xCount : α → List ℤ}
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hL : ComputableInPolyTime L encIn encIntBin)
    (hE : ComputableInPolyTime E encIn encIntBin)
    (hT : ComputableInPolyTime T encIn encIntBin)
    (hx : ComputableInPolyTime xNum encIn (encList encIntBin))
    (hc : ComputableInPolyTime xCount encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => roundStep (len x) (L x) (E x) (T x) (xNum x) (xCount x))
      encIn (encList encIntBin) := by
  refine poly_eq ?_ fun x => (roundStep_eq (len x) (L x) (E x) (T x) (xNum x) (xCount x)).symm
  have hq := ComputableInPolyTime.mapWith
    (encP := encPair (encPair (encPair (encPair encIntBin encIntBin) encIntBin)
      (encList encIntBin)) (encList encIntBin))
    (f := fun q =>
      ((q.1.1.1.1.2 - 1) * q.1.1.1.2 * q.1.1.2.getD q.2 0 +
        q.1.1.1.1.1 * q.1.2.getD q.2 0) / (q.1.1.1.1.2 * q.1.1.1.2))
    (by fun_prop) ((((hL.prod hE).prod hT).prod hx).prod hc) (range' hlen)
  have hrem := ComputableInPolyTime.intBin_sub' hL (intBin_sum' hq)
  exact ComputableInPolyTime.mapWith
    (encP := encPair (encList encIntBin) encIntBin)
    (f := fun q => if q.2 = 0 then q.1.1.getD q.2 0 + q.1.2 else q.1.1.getD q.2 0)
    (ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop) (by fun_prop))
    (hq.prod hrem) (range' hlen)

private lemma poly_descentInit' {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {s : α → ℕ}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun x => descentInit (c x) (s x)) encIn encDescentState := by
  refine poly_eq ?_ fun x => (descentInit_eq (c x) (s x)).symm
  have hL := poly_descentGridL' hc hs
  have hm := bimatrix_rows' hc
  have hn := bimatrix_cols' hc
  have hx := ComputableInPolyTime.mapWith (encP := encIntBin)
    (f := fun q => if q.2 = 0 then q.1 else 0)
    (ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop) (ComputableInPolyTime.const 0))
    hL (range' hm)
  have hy := ComputableInPolyTime.mapWith (encP := encIntBin)
    (f := fun q => if q.2 = 0 then q.1 else 0)
    (ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop) (ComputableInPolyTime.const 0))
    hL (range' hn)
  exact encDescentState_mk_polyTime (ComputableInPolyTime.const false) hx hy
    (ComputableInPolyTime.replicate hm (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.replicate hn (ComputableInPolyTime.const 0))

private lemma poly_descentStep :
    ComputableInPolyTime
      (fun p : (BimatrixCode × ℕ) × DescentState => descentStep p.1.1 p.1.2 p.2)
      (encPair (encPair encBimatrix encUnary) encDescentState) encDescentState := by
  have hc : ComputableInPolyTime (fun p : (BimatrixCode × ℕ) × DescentState => p.1.1)
      (encPair (encPair encBimatrix encUnary) encDescentState) encBimatrix := by fun_prop
  have hs : ComputableInPolyTime (fun p : (BimatrixCode × ℕ) × DescentState => p.1.2)
      (encPair (encPair encBimatrix encUnary) encDescentState) encUnary := by fun_prop
  have hst : ComputableInPolyTime (fun p : (BimatrixCode × ℕ) × DescentState => p.2)
      (encPair (encPair encBimatrix encUnary) encDescentState) encDescentState := by fun_prop
  have hm := bimatrix_rows' hc
  have hn := bimatrix_cols' hc
  have hxN := encDescentState_xNum_polyTime hst
  have hyN := encDescentState_yNum_polyTime hst
  have hpN := encDescentState_pNum_polyTime hst
  have hqN := encDescentState_qNum_polyTime hst
  have hL := poly_descentGridL' hc hs
  have hE := poly_descentStepE' hs
  have hT := poly_saddleRoundsT' hc hs
  have hTZ := intBin_natCast_unary' hT
  have hK := poly_saddleGridK' hc hs
  have hP := poly_mkSaddleParam' hc hs hL hK hxN hyN
  have hsol := poly_solveSaddleInt' hP hT
  have hgInt := poly_gridMaxRegretInt' hc hL hxN hyN
  have hS := ComputableInPolyTime.intBin_mul'
    (ComputableInPolyTime.intBin_mul' (bimatrix_clearScale' hc) hL) hL
  have hcond := ComputableInPolyTime.intBin_lt'
    (ComputableInPolyTime.intBin_mul'
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 4) (intBin_natCast_unary' hs))
      (ComputableInPolyTime.intBin_sub' (encSaddleState_valSum_polyTime hsol)
        (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.intBin_mul' hTZ hK) hgInt)))
    (ComputableInPolyTime.intBin_mul'
      (ComputableInPolyTime.intBin_mul'
        (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (-3)) hTZ) hK) hS)
  have hstep1 := encDescentState_mk_polyTime (ComputableInPolyTime.const false)
    (poly_roundStep' hm hL hE hTZ hxN (encSaddleState_xCount_polyTime hsol))
    (poly_roundStep' hn hL hE hTZ hyN (encSaddleState_yCount_polyTime hsol))
    hpN hqN
  have hstep2 := encDescentState_mk_polyTime (ComputableInPolyTime.const true)
    hxN hyN
    (encList_take' (encSaddleState_uSum_polyTime hsol) hm)
    (encList_drop' (encSaddleState_uSum_polyTime hsol) hm)
  exact poly_eq
    (ComputableInPolyTime.ite' (encDescentState_stopped_polyTime hst) hst
      (ComputableInPolyTime.ite_decide hcond hstep1 hstep2))
    fun p => (descentStep_eq p.1.1 p.1.2 p.2).symm

private lemma length_encDescentState_le (st : DescentState) {L B : ℕ}
    (hx_l : st.xNum.length ≤ L) (hy_l : st.yNum.length ≤ L)
    (hp_l : st.pNum.length ≤ L) (hq_l : st.qNum.length ≤ L)
    (hx_s : ∀ z ∈ st.xNum, z.natAbs.size ≤ B)
    (hy_s : ∀ z ∈ st.yNum, z.natAbs.size ≤ B)
    (hp_s : ∀ z ∈ st.pNum, z.natAbs.size ≤ B)
    (hq_s : ∀ z ∈ st.qNum, z.natAbs.size ≤ B) :
    (encDescentState st).length ≤ 16 * (L * (2 * (B + 1) + 1) + 1) := by
  have hL_le : ∀ l : List ℤ, l.length ≤ L → (∀ z ∈ l, z.natAbs.size ≤ B) →
      (encList encIntBin l).length ≤ L * (2 * (B + 1) + 1) := fun l hl hs => by
    have h1 := length_encList_le encIntBin l (b := B + 1) fun z hz => by
      rw [length_encIntBin]; exact Nat.add_le_add_right (hs z hz) 1
    exact h1.trans (Nat.mul_le_mul_right _ hl)
  have h1 := hL_le st.xNum hx_l hx_s
  have h2 := hL_le st.yNum hy_l hy_s
  have h3 := hL_le st.pNum hp_l hp_s
  have h4 := hL_le st.qNum hq_l hq_s
  simp only [encDescentState_apply, encDescentStateFields, length_encPair, encBool_apply,
    List.length_singleton]
  omega

private lemma poly_runDescent :
    ComputableInPolyTime (fun p : ℕ × BimatrixCode => runDescent p.1 p.2)
      (encPair encUnary encBimatrix) encDescentState := by
  have hk : ComputableInPolyTime (fun p : ℕ × BimatrixCode => p.1)
      (encPair encUnary encBimatrix) encUnary := by fun_prop
  have hc : ComputableInPolyTime (fun p : ℕ × BimatrixCode => p.2)
      (encPair encUnary encBimatrix) encBimatrix := by fun_prop
  have hs : ComputableInPolyTime (fun p : ℕ × BimatrixCode => p.1 + 3)
      (encPair encUnary encBimatrix) encUnary :=
    ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 3)
  have hpar : ComputableInPolyTime (fun p : ℕ × BimatrixCode => (p.2, p.1 + 3))
      (encPair encUnary encBimatrix) (encPair encBimatrix encUnary) := hc.prod hs
  have hcnt : ComputableInPolyTime
      (fun p : ℕ × BimatrixCode => if isNormalizedB p.2 then descentIters (p.1 + 3) else 0)
      (encPair encUnary encBimatrix) encUnary :=
    ComputableInPolyTime.ite' (poly_isNormalizedB' hc)
      (poly_descentIters' hs) (ComputableInPolyTime.const 0)
  have hinit : ComputableInPolyTime (fun p : ℕ × BimatrixCode => descentInit p.2 (p.1 + 3))
      (encPair encUnary encBimatrix) encDescentState := poly_descentInit' hc hs
  have hbd_poly : PolyBounded
      (fun p : ℕ × BimatrixCode => (encPair encUnary encBimatrix p).length)
      (fun p => 16 * ((encPair encUnary encBimatrix p).length *
        (2 * (10 * (encPair encUnary encBimatrix p).length + 45 + 1) + 1) + 1)) := by
    refine PolyBounded.of_polynomiallyBounded
      (fun p => (encPair encUnary encBimatrix p).length)
      (bound := fun N => 16 * (N * (2 * (10 * N + 45 + 1) + 1) + 1)) ?_
    fun_prop
  have hstates : ∀ (p : ℕ × BimatrixCode),
      ∀ i ≤ (if isNormalizedB p.2 then descentIters (p.1 + 3) else 0),
        (encDescentState ((descentStep p.2 (p.1 + 3))^[i] (descentInit p.2 (p.1 + 3)))).length ≤
          16 * ((encPair encUnary encBimatrix p).length *
            (2 * (10 * (encPair encUnary encBimatrix p).length + 45 + 1) + 1) + 1) := by
    intro p i hi
    set N := (encPair encUnary encBimatrix p).length
    have hk_le : p.1 ≤ N := by
      simp only [N, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hc_len : (encBimatrix p.2).length ≤ N := by simp only [N, length_encPair]; omega
    have hm : p.2.rows ≤ N := (bimatrix_rows_le_enc p.2).trans hc_len
    have hn : p.2.cols ≤ N := (bimatrix_cols_le_enc p.2).trans hc_len
    have hL_sz : (descentGridL p.2 (p.1 + 3)).natAbs.size ≤ 10 * N + 45 := by
      rw [descentGridL_eq]
      exact (natAbs_size_descentGridL_le hm hn (by omega)).trans (by omega)
    by_cases hnorm : isNormalizedB p.2 = true
    · have hcN : IsNormalizedCode p.2 := (isNormalizedCode_iff_isNormalizedB p.2).2 hnorm
      have hinv := descent_iter_inv hcN (s := p.1 + 3) (by omega) i
      have hTK_sz : ((saddleRoundsT p.2 (p.1 + 3) : ℤ) * saddleGridK p.2 (p.1 + 3)).natAbs.size ≤
          10 * N + 45 := by
        rw [saddleGridK_eq, saddleRoundsT_eq]
        exact natAbs_size_TK_le hm hn (by omega)
      have hbd : ∀ {l : List ℤ} {M : ℤ},
          (∀ z ∈ l, 0 ≤ z) → l.sum ≤ M → M.natAbs.size ≤ 10 * N + 45 →
          ∀ z ∈ l, z.natAbs.size ≤ 10 * N + 45 := fun {l M} hnn hsum hM z hz => by
        have h0 := hnn z hz
        have hle := (mem_le_sum_of_nonneg hnn hz).trans hsum
        exact (natAbs_size_le_of_le (by omega)).trans hM
      exact length_encDescentState_le _ (L := N) (B := 10 * N + 45)
        (hinv.hx_len.le.trans hm) (hinv.hy_len.le.trans hn)
        (hinv.hp_len.le.trans hm) (hinv.hq_len.le.trans hn)
        (hbd hinv.hx_nn hinv.hx_sum.le hL_sz)
        (hbd hinv.hy_nn hinv.hy_sum.le hL_sz)
        (hbd hinv.hp_nn hinv.hp_sum hTK_sz)
        (hbd hinv.hq_nn hinv.hq_sum hTK_sz)
    · simp only [ite_eq_right (fun h => absurd h hnorm), Nat.le_zero] at hi
      subst hi
      simp only [Function.iterate_zero_apply]
      exact length_encDescentState_le _ (L := N) (B := 10 * N + 45)
        (by simp only [descentInit_eq, List.length_map, List.length_range]; exact hm)
        (by simp only [descentInit_eq, List.length_map, List.length_range]; exact hn)
        (by simp only [descentInit_eq, List.length_replicate]; exact hm)
        (by simp only [descentInit_eq, List.length_replicate]; exact hn)
        (fun z hz => by
          simp only [descentInit_eq, List.mem_map, List.mem_range] at hz
          rcases hz with ⟨_, -, rfl⟩; split_ifs <;> [exact hL_sz; simp])
        (fun z hz => by
          simp only [descentInit_eq, List.mem_map, List.mem_range] at hz
          rcases hz with ⟨_, -, rfl⟩; split_ifs <;> [exact hL_sz; simp])
        (fun z hz => by simp only [descentInit_eq, List.mem_replicate] at hz; simp [hz.2])
        (fun z hz => by simp only [descentInit_eq, List.mem_replicate] at hz; simp [hz.2])
  have hiter := ComputableInPolyTime.iterateWith
    (encPar := encPair encBimatrix encUnary) (encState := encDescentState)
    (step := fun par : BimatrixCode × ℕ => descentStep par.1 par.2)
    hpar hcnt hinit poly_descentStep hbd_poly hstates
  exact poly_eq hiter fun p => (runDescent_eq p.1 p.2).symm

private lemma poly_extractRowDual' {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {st : α → DescentState}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (hst : ComputableInPolyTime st encIn encDescentState) :
    ComputableInPolyTime (fun x => extractRowDual (c x) (st x)) encIn encScaledStrat := by
  refine poly_eq ?_ fun x => (extractRowDual_eq (c x) (st x)).symm
  have hpN := encDescentState_pNum_polyTime hst
  have hsP := intBin_sum' hpN
  have hm := bimatrix_rows' hc
  have hn := bimatrix_cols' hc
  have hmv := poly_matVecInt' hm hn (poly_clearMatA' hc) (encDescentState_yNum_polyTime hst)
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.intBin_lt' (ComputableInPolyTime.const 0) hsP)
    (encScaledStrat_mk_polyTime hpN hsP)
    (encScaledStrat_mk_polyTime (poly_unitVec' hm (poly_argmaxIdx' hmv))
      (ComputableInPolyTime.const 1))

private lemma poly_extractColDual' {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {st : α → DescentState}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (hst : ComputableInPolyTime st encIn encDescentState) :
    ComputableInPolyTime (fun x => extractColDual (c x) (st x)) encIn encScaledStrat := by
  refine poly_eq ?_ fun x => (extractColDual_eq (c x) (st x)).symm
  have hqN := encDescentState_qNum_polyTime hst
  have hsQ := intBin_sum' hqN
  have hm := bimatrix_rows' hc
  have hn := bimatrix_cols' hc
  have hmv := poly_matVecInt' hn hm (poly_transposeInt' hm hn (poly_clearMatB' hc))
    (encDescentState_xNum_polyTime hst)
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.intBin_lt' (ComputableInPolyTime.const 0) hsQ)
    (encScaledStrat_mk_polyTime hqN hsQ)
    (encScaledStrat_mk_polyTime (poly_unitVec' hn (poly_argmaxIdx' hmv))
      (ComputableInPolyTime.const 1))

end DescentPolyTime

/-! ### Part 4: Polynomial-time certificates for `Algorithm` & Headline Theorems -/

section AlgorithmPolyTime

private lemma poly_toRatList' {α : Type} {encIn : α ↪ List Bool} {u : α → ScaledStrat}
    (hu : ComputableInPolyTime u encIn encScaledStrat) :
    ComputableInPolyTime (fun x => (u x).toRatList) encIn (encList encRat) := by
  refine poly_eq ?_ fun x => (ScaledStrat.toRatList_eq (u x)).symm
  exact ComputableInPolyTime.mapWith (encP := encIntBin)
    (f := fun q => Rat.divInt q.2 q.1) (by fun_prop)
    (encScaledStrat_den_polyTime hu) (encScaledStrat_vec_polyTime hu)

private lemma poly_mixRat' {α : Type} {encIn : α ↪ List Bool}
    {len : α → ℕ} {p : α → ℚ} {u v : α → ScaledStrat}
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hp : ComputableInPolyTime p encIn encRat)
    (hu : ComputableInPolyTime u encIn encScaledStrat)
    (hv : ComputableInPolyTime v encIn encScaledStrat) :
    ComputableInPolyTime (fun x => ScaledStrat.mixRat (len x) (p x) (u x) (v x))
      encIn encScaledStrat := by
  refine poly_eq ?_ fun x => (ScaledStrat.mixRat_eq (len x) (p x) (u x) (v x)).symm
  have hpN := rat_num' hp
  have hpD := intBin_natCast' (rat_den' hp)
  have huD := encScaledStrat_den_polyTime hu
  have hvD := encScaledStrat_den_polyTime hv
  have hvec := ComputableInPolyTime.mapWith
    (encP := encPair (encPair (encPair encIntBin encIntBin) encScaledStrat) encScaledStrat)
    (f := fun q =>
      q.1.1.1.1 * q.1.2.den * q.1.1.2.vec.getD q.2 0 +
        (q.1.1.1.2 - q.1.1.1.1) * q.1.1.2.den * q.1.2.vec.getD q.2 0)
    (by fun_prop) (((hpN.prod hpD).prod hu).prod hv) (range' hlen)
  have hden := ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.intBin_mul' hpD huD) hvD
  exact encScaledStrat_mk_polyTime hvec hden

private lemma poly_scaledPayoff1' {α : Type} {encIn : α ↪ List Bool}
    {D : α → ℤ} {m n : α → ℕ} {A : α → List (List ℤ)} {x y : α → ScaledStrat}
    (hD : ComputableInPolyTime D encIn encIntBin)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hA : ComputableInPolyTime A encIn encIntTable)
    (hx : ComputableInPolyTime x encIn encScaledStrat)
    (hy : ComputableInPolyTime y encIn encScaledStrat) :
    ComputableInPolyTime (fun z => scaledPayoff1 (D z) (m z) (n z) (A z) (x z) (y z))
      encIn encRat := by
  refine poly_eq ?_ fun z => (scaledPayoff1_eq (D z) (m z) (n z) (A z) (x z) (y z)).symm
  exact ComputableInPolyTime.rat_divInt'
    (poly_matBilinInt' hm hn hA (encScaledStrat_vec_polyTime hx) (encScaledStrat_vec_polyTime hy))
    (ComputableInPolyTime.intBin_mul'
      (ComputableInPolyTime.intBin_mul' hD (encScaledStrat_den_polyTime hx))
      (encScaledStrat_den_polyTime hy))

private lemma poly_scaledPayoff2' {α : Type} {encIn : α ↪ List Bool}
    {D : α → ℤ} {m n : α → ℕ} {Bt : α → List (List ℤ)} {x y : α → ScaledStrat}
    (hD : ComputableInPolyTime D encIn encIntBin)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hBt : ComputableInPolyTime Bt encIn encIntTable)
    (hx : ComputableInPolyTime x encIn encScaledStrat)
    (hy : ComputableInPolyTime y encIn encScaledStrat) :
    ComputableInPolyTime (fun z => scaledPayoff2 (D z) (m z) (n z) (Bt z) (x z) (y z))
      encIn encRat := by
  refine poly_eq ?_ fun z => (scaledPayoff2_eq (D z) (m z) (n z) (Bt z) (x z) (y z)).symm
  exact ComputableInPolyTime.rat_divInt'
    (poly_matBilinInt' hn hm hBt (encScaledStrat_vec_polyTime hy) (encScaledStrat_vec_polyTime hx))
    (ComputableInPolyTime.intBin_mul'
      (ComputableInPolyTime.intBin_mul' hD (encScaledStrat_den_polyTime hx))
      (encScaledStrat_den_polyTime hy))

private lemma poly_scaledMaxRegret' {α : Type} {encIn : α ↪ List Bool}
    {D : α → ℤ} {m n : α → ℕ} {A Bt : α → List (List ℤ)} {x y : α → ScaledStrat}
    (hD : ComputableInPolyTime D encIn encIntBin)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hA : ComputableInPolyTime A encIn encIntTable)
    (hBt : ComputableInPolyTime Bt encIn encIntTable)
    (hx : ComputableInPolyTime x encIn encScaledStrat)
    (hy : ComputableInPolyTime y encIn encScaledStrat) :
    ComputableInPolyTime (fun z => scaledMaxRegret (D z) (m z) (n z) (A z) (Bt z) (x z) (y z))
      encIn encRat := by
  refine poly_eq ?_ fun z => (scaledMaxRegret_eq (D z) (m z) (n z) (A z) (Bt z) (x z) (y z)).symm
  have hxv := encScaledStrat_vec_polyTime hx
  have hyv := encScaledStrat_vec_polyTime hy
  have hxd := encScaledStrat_den_polyTime hx
  have hyd := encScaledStrat_den_polyTime hy
  have hden := ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.intBin_mul' hD hxd) hyd
  have hregR := ComputableInPolyTime.rat_divInt'
    (ComputableInPolyTime.intBin_sub'
      (ComputableInPolyTime.intBin_mul' hxd (poly_maxListInt' (poly_matVecInt' hm hn hA hyv)))
      (poly_matBilinInt' hm hn hA hxv hyv)) hden
  have hregC := ComputableInPolyTime.rat_divInt'
    (ComputableInPolyTime.intBin_sub'
      (ComputableInPolyTime.intBin_mul' hyd (poly_maxListInt' (poly_matVecInt' hn hm hBt hxv)))
      (poly_matBilinInt' hn hm hBt hyv hxv)) hden
  exact rat_max' hregR hregC

private lemma poly_betterScaled' {α : Type} {encIn : α ↪ List Bool}
    {D : α → ℤ} {m n : α → ℕ} {A Bt : α → List (List ℤ)} {x1 y1 x2 y2 : α → ScaledStrat}
    (hD : ComputableInPolyTime D encIn encIntBin)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hA : ComputableInPolyTime A encIn encIntTable)
    (hBt : ComputableInPolyTime Bt encIn encIntTable)
    (hx1 : ComputableInPolyTime x1 encIn encScaledStrat)
    (hy1 : ComputableInPolyTime y1 encIn encScaledStrat)
    (hx2 : ComputableInPolyTime x2 encIn encScaledStrat)
    (hy2 : ComputableInPolyTime y2 encIn encScaledStrat) :
    ComputableInPolyTime
      (fun z => betterScaled (D z) (m z) (n z) (A z) (Bt z) (x1 z) (y1 z) (x2 z) (y2 z))
      encIn (encPair encScaledStrat encScaledStrat) := by
  refine poly_eq ?_ fun z =>
    (betterScaled_eq (D z) (m z) (n z) (A z) (Bt z) (x1 z) (y1 z) (x2 z) (y2 z)).symm
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.rat_le'
      (poly_scaledMaxRegret' hD hm hn hA hBt hx1 hy1)
      (poly_scaledMaxRegret' hD hm hn hA hBt hx2 hy2))
    (hx1.prod hy1) (hx2.prod hy2)

private lemma poly_bestRowScaled' {α : Type} {encIn : α ↪ List Bool}
    {m n : α → ℕ} {A : α → List (List ℤ)} {y : α → ScaledStrat}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hA : ComputableInPolyTime A encIn encIntTable)
    (hy : ComputableInPolyTime y encIn encScaledStrat) :
    ComputableInPolyTime (fun z => bestRowScaled (m z) (n z) (A z) (y z))
      encIn encScaledStrat := by
  refine poly_eq ?_ fun z => (bestRowScaled_eq (m z) (n z) (A z) (y z)).symm
  exact encScaledStrat_mk_polyTime
    (poly_unitVec' hm (poly_argmaxIdx' (poly_matVecInt' hm hn hA (encScaledStrat_vec_polyTime hy))))
    (ComputableInPolyTime.const 1)

private lemma poly_improvedCase4Scaled' {α : Type} {encIn : α ↪ List Bool}
    {D : α → ℤ} {m n : α → ℕ} {A Bt : α → List (List ℤ)} {x_s w wHat y_s z : α → ScaledStrat}
    (hD : ComputableInPolyTime D encIn encIntBin)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hA : ComputableInPolyTime A encIn encIntTable)
    (hBt : ComputableInPolyTime Bt encIn encIntTable)
    (hx : ComputableInPolyTime x_s encIn encScaledStrat)
    (hw : ComputableInPolyTime w encIn encScaledStrat)
    (hwH : ComputableInPolyTime wHat encIn encScaledStrat)
    (hy : ComputableInPolyTime y_s encIn encScaledStrat)
    (hz : ComputableInPolyTime z encIn encScaledStrat) :
    ComputableInPolyTime
      (fun a => improvedCase4Scaled (D a) (m a) (n a) (A a) (Bt a)
        (x_s a) (w a) (wHat a) (y_s a) (z a))
      encIn (encPair encScaledStrat encScaledStrat) := by
  refine poly_eq ?_ fun a =>
    (improvedCase4Scaled_eq (D a) (m a) (n a) (A a) (Bt a)
      (x_s a) (w a) (wHat a) (y_s a) (z a)).symm
  have hlam := ComputableInPolyTime.rat_sub'
    (poly_scaledPayoff1' hD hm hn hA hw hz) (poly_scaledPayoff1' hD hm hn hA hx hz)
  have hmu := ComputableInPolyTime.rat_sub'
    (poly_scaledPayoff2' hD hm hn hBt hw hz) (poly_scaledPayoff2' hD hm hn hBt hw hy)
  have hvr := ComputableInPolyTime.rat_sub'
    (poly_scaledPayoff1' hD hm hn hA hw hy) (poly_scaledPayoff1' hD hm hn hA hwH hy)
  have htr := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_sub'
      (ComputableInPolyTime.rat_sub'
        (poly_scaledPayoff1' hD hm hn hA hwH hz) (poly_scaledPayoff1' hD hm hn hA hw hz)) hvr)
    (ComputableInPolyTime.const 2)
  have hmh := ComputableInPolyTime.rat_sub'
    (poly_scaledPayoff2' hD hm hn hBt hwH hz) (poly_scaledPayoff2' hD hm hn hBt hwH hy)
  have hvt := ComputableInPolyTime.rat_add' hvr htr
  have hcond := and_decide'
    (ComputableInPolyTime.rat_le'
      (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_sub' hmu hlam)
        (ComputableInPolyTime.const 2)) hvt)
    (ComputableInPolyTime.rat_le'
      (ComputableInPolyTime.rat_sub' (ComputableInPolyTime.rat_sub' hmu hvr) htr) hmh)
  have hp := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_sub'
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 2) hvt)
      (ComputableInPolyTime.rat_sub' hmu hlam))
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 2) hvt)
  have hbr1 := poly_betterScaled' hD hm hn hA hBt (poly_mixRat' hm hp hw hwH) hz hx hy
  have hmu2 := ComputableInPolyTime.rat_div' hmu (ComputableInPolyTime.const 2)
  have hq := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_sub'
      (ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const 1) hmu2) htr)
    (ComputableInPolyTime.rat_sub'
      (ComputableInPolyTime.rat_sub'
        (ComputableInPolyTime.rat_add' (ComputableInPolyTime.const 1) hmu2) hlam) htr)
  have hyH := poly_mixRat' hn (ComputableInPolyTime.const (1 / 2 : ℚ)) hy hz
  have h1q := ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const 1) hq
  have hbr2 := poly_betterScaled' hD hm hn hA hBt hw (poly_mixRat' hn h1q hyH hz) hx hy
  exact ComputableInPolyTime.ite_decide hcond hbr1 hbr2

private lemma poly_improvedStrategyScaled' {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {st : α → DescentState} {L : α → ℤ}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (hst : ComputableInPolyTime st encIn encDescentState)
    (hL : ComputableInPolyTime L encIn encIntBin) :
    ComputableInPolyTime (fun x => improvedStrategyScaled (c x) (st x) (L x))
      encIn (encPair encScaledStrat encScaledStrat) := by
  refine poly_eq ?_ fun x => (improvedStrategyScaled_eq (c x) (st x) (L x)).symm
  have hD := bimatrix_clearScale' hc
  have hm := bimatrix_rows' hc
  have hn := bimatrix_cols' hc
  have hA := poly_clearMatA' hc
  have hBt := poly_transposeInt' hm hn (poly_clearMatB' hc)
  have hx_s := encScaledStrat_mk_polyTime (encDescentState_xNum_polyTime hst) hL
  have hy_s := encScaledStrat_mk_polyTime (encDescentState_yNum_polyTime hst) hL
  have hw := poly_extractRowDual' hc hst
  have hz := poly_extractColDual' hc hst
  have hlam := ComputableInPolyTime.rat_sub'
    (poly_scaledPayoff1' hD hm hn hA hw hz) (poly_scaledPayoff1' hD hm hn hA hx_s hz)
  have hmu := ComputableInPolyTime.rat_sub'
    (poly_scaledPayoff2' hD hm hn hBt hw hz) (poly_scaledPayoff2' hD hm hn hBt hw hy_s)
  have hmin := rat_min' hlam hmu
  have hmax := rat_max' hlam hmu
  have hyH := poly_mixRat' hn (ComputableInPolyTime.const (1 / 2 : ℚ)) hy_s hz
  have hwHat := poly_bestRowScaled' hm hn hA hyH
  have hcase4 := poly_improvedCase4Scaled' hD hm hn hA hBt hx_s hw hwHat hy_s hz
  have hxH := poly_mixRat' hm (ComputableInPolyTime.const (1 / 2 : ℚ)) hx_s hw
  have hzHat := poly_bestRowScaled' hn hm hBt hxH
  have hsw := poly_improvedCase4Scaled' hD hn hm hBt hA hy_s hz hzHat hx_s hw
  have hcase5 := (ComputableInPolyTime.snd encScaledStrat encScaledStrat |>.comp hsw).prod
    (ComputableInPolyTime.fst encScaledStrat encScaledStrat |>.comp hsw)
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.rat_le' hmin (ComputableInPolyTime.const (1 / 2 : ℚ)))
    (hx_s.prod hy_s)
    (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.rat_le' (ComputableInPolyTime.const (2 / 3 : ℚ)) hmin)
      (hw.prod hz)
      (ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.rat_le' hmax (ComputableInPolyTime.const (2 / 3 : ℚ)))
        (hx_s.prod hy_s)
        (ComputableInPolyTime.ite_decide
          (ComputableInPolyTime.rat_le' hlam (ComputableInPolyTime.const (2 / 3 : ℚ)))
          hcase4 hcase5)))

/-- Executable Descent Phase returning rational strategy pairs `((x_s, y_s), (w, z))` for
Lemma 1 (`main.tex:206–208`), using only canonical upstream `StrategyPair` outputs. -/
@[expose, nolint defsWithUnderscore] def runDescentPairs (k : ℕ) (c : BimatrixCode) :
    StrategyPair × StrategyPair :=
  if isNormalizedB c then
    let st := runDescent k c; let L := descentGridL c (k + 3)
    (⟨(⟨st.xNum, L⟩ : ScaledStrat).toRatList, (⟨st.yNum, L⟩ : ScaledStrat).toRatList⟩,
     ⟨(extractRowDual c st).toRatList, (extractColDual c st).toRatList⟩)
  else (⟨[], []⟩, ⟨[], []⟩)

/-- **Lemma 1 (Descent Phase, `main.tex:206–208`)**:
`runDescentPairs` is computable in deterministic polynomial time in `(k, c)` (with `k` in unary
and `c` in `encBimatrix`) on a multi-tape Turing machine, and for every normalized `c` outputs
valid rational strategy pairs `((x_s, y_s), (w, z))` certifying a
`StationaryDualData c.toGame (3 / (4 * (k + 3))) (1 / (12 * (k + 3)))` (hence a
`(3 / (4 * (k + 3)))`-approximate stationary point with `(1 / (12 * (k + 3)))`-approximate
best-response dual strategies `w, z`). -/
theorem theorem_descent_phase :
    ComputableInPolyTime (fun p : ℕ × BimatrixCode => runDescentPairs p.1 p.2)
      (encPair encUnary encBimatrix) (encPair encWitness encWitness) ∧
    ∀ (k : ℕ) {c : BimatrixCode} (hc : IsNormalizedCode c),
      have : Nonempty (Fin c.rows) := ⟨⟨0, hc.rows_pos⟩⟩
      have : Nonempty (Fin c.cols) := ⟨⟨0, hc.cols_pos⟩⟩
      let res := runDescentPairs k c
      res.1.x.length = c.rows ∧ (∀ q ∈ res.1.x, 0 ≤ q) ∧ res.1.x.sum = 1 ∧
      res.1.y.length = c.cols ∧ (∀ q ∈ res.1.y, 0 ≤ q) ∧ res.1.y.sum = 1 ∧
      res.2.x.length = c.rows ∧ (∀ q ∈ res.2.x, 0 ≤ q) ∧ res.2.x.sum = 1 ∧
      res.2.y.length = c.cols ∧ (∀ q ∈ res.2.y, 0 ≤ q) ∧ res.2.y.sum = 1 ∧
      ∃ D : StationaryDualData c.toGame (3 / (4 * ((k + 3 : ℕ) : ℝ)))
          (1 / (12 * ((k + 3 : ℕ) : ℝ))),
        D.x_s = BimatrixCode.strategyVec res.1.x ∧ D.y_s = BimatrixCode.strategyVec res.1.y ∧
        D.w = BimatrixCode.strategyVec res.2.x ∧ D.z = BimatrixCode.strategyVec res.2.y := by
  refine ⟨?_, ?_⟩
  · unfold runDescentPairs
    have hk : ComputableInPolyTime (fun p : ℕ × BimatrixCode => p.1)
        (encPair encUnary encBimatrix) encUnary := by fun_prop
    have hc : ComputableInPolyTime (fun p : ℕ × BimatrixCode => p.2)
        (encPair encUnary encBimatrix) encBimatrix := by fun_prop
    have hL := poly_descentGridL' hc
      (ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 3))
    have hp1 := encWitness_mk_polyTime
      (poly_toRatList' (encScaledStrat_mk_polyTime
        (encDescentState_xNum_polyTime poly_runDescent) hL))
      (poly_toRatList' (encScaledStrat_mk_polyTime
        (encDescentState_yNum_polyTime poly_runDescent) hL))
    have hp2 := encWitness_mk_polyTime
      (poly_toRatList' (poly_extractRowDual' hc poly_runDescent))
      (poly_toRatList' (poly_extractColDual' hc poly_runDescent))
    exact ComputableInPolyTime.ite' (poly_isNormalizedB' hc) (hp1.prod hp2)
      (ComputableInPolyTime.const (StrategyPair.mk [] [], StrategyPair.mk [] []))
  · intro k c hc _ _ res
    have hnormB : isNormalizedB c = true := (isNormalizedCode_iff_isNormalizedB c).1 hc
    obtain ⟨-, hx_v, hy_v, hw_v, hz_v, D, hx_eq, hy_eq, hw_eq, hz_eq⟩ := runDescent_spec k hc
    obtain ⟨x1, x2, x3, x4⟩ := ScaledStrat.toRatList_spec hx_v
    obtain ⟨y1, y2, y3, y4⟩ := ScaledStrat.toRatList_spec hy_v; obtain ⟨w1, w2, w3, w4⟩ :=
      ScaledStrat.toRatList_spec hw_v; obtain ⟨z1, z2, z3, z4⟩ := ScaledStrat.toRatList_spec hz_v
    have hres : res = (StrategyPair.mk
        (⟨(runDescent k c).xNum, descentGridL c (k + 3)⟩ : ScaledStrat).toRatList
        (⟨(runDescent k c).yNum, descentGridL c (k + 3)⟩ : ScaledStrat).toRatList,
      StrategyPair.mk (extractRowDual c (runDescent k c)).toRatList
        (extractColDual c (runDescent k c)).toRatList) := by
      dsimp only [res, runDescentPairs]; simp [hnormB]
    rw [hres]; exact ⟨x1, x2, x3, y1, y2, y3, w1, w2, w3, z1, z2, z3, D,
      by rw [hx_eq, x4], by rw [hy_eq, y4], by rw [hw_eq, w4], by rw [hz_eq, z4]⟩

/-- **Fixed-`δ` Lemma 1 (Descent Phase, `main.tex:206–208`)**: for every real `δ > 0`, there is a
polynomial-time computable function outputting valid rational `((x_s, y_s), (w, z))` certifying a
`StationaryDualData c.toGame δ (min (1 / 12) δ)` (with `ρ`-active-set duals repairing the
exact-BR fixed-step box). -/
theorem theorem_descent_phase_for {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : BimatrixCode → StrategyPair × StrategyPair,
      ComputableInPolyTime f encBimatrix (encPair encWitness encWitness) ∧
      ∀ {c : BimatrixCode} (hc : IsNormalizedCode c),
        have : Nonempty (Fin c.rows) := ⟨⟨0, hc.rows_pos⟩⟩
        have : Nonempty (Fin c.cols) := ⟨⟨0, hc.cols_pos⟩⟩
        let res := f c
        res.1.x.length = c.rows ∧ (∀ q ∈ res.1.x, 0 ≤ q) ∧ res.1.x.sum = 1 ∧
        res.1.y.length = c.cols ∧ (∀ q ∈ res.1.y, 0 ≤ q) ∧ res.1.y.sum = 1 ∧
        res.2.x.length = c.rows ∧ (∀ q ∈ res.2.x, 0 ≤ q) ∧ res.2.x.sum = 1 ∧
        res.2.y.length = c.cols ∧ (∀ q ∈ res.2.y, 0 ≤ q) ∧ res.2.y.sum = 1 ∧
        ∃ D : StationaryDualData c.toGame δ (min (1 / 12) δ),
          D.x_s = BimatrixCode.strategyVec res.1.x ∧ D.y_s = BimatrixCode.strategyVec res.1.y ∧
          D.w = BimatrixCode.strategyVec res.2.x ∧ D.z = BimatrixCode.strategyVec res.2.y := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have hpoly : ComputableInPolyTime (fun c => runDescentPairs k c) encBimatrix
      (encPair encWitness encWitness) := poly_eq (theorem_descent_phase.1.comp
    ((ComputableInPolyTime.const k).prod ComputableInPolyTime.id')) fun _ => rfl
  refine ⟨fun c => runDescentPairs k c, hpoly, fun {c} hc => ?_⟩
  intro _ _ _
  obtain ⟨x1, x2, x3, y1, y2, y3, w1, w2, w3, z1, z2, z3, D, hx, hy, hw, hz⟩ :=
    theorem_descent_phase.2 k hc
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : 3 / (4 * ((k + 3 : ℕ) : ℝ)) ≤ δ := by
    push_cast; exact le_trans (by rw [div_le_div_iff₀ (by positivity) hk_pos]; nlinarith) hk.le
  have h2 : 1 / (12 * ((k + 3 : ℕ) : ℝ)) ≤ min (1 / 12) δ := by
    push_cast; refine le_min (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
      (le_trans (by rw [div_le_div_iff₀ (by positivity) hk_pos]; nlinarith) hk.le)
  exact ⟨x1, x2, x3, y1, y2, y3, w1, w2, w3, z1, z2, z3, D.mono h1 h2,
    by rw [StationaryDualData.mono_x_s]; exact hx, by rw [StationaryDualData.mono_y_s]; exact hy,
    by rw [StationaryDualData.mono_w]; exact hw, by rw [StationaryDualData.mono_z]; exact hz⟩

/-- Uniform MultiTape Turing-machine polynomial-time certificate for `computeApproxNash` in unary
precision `k` and binary rational bimatrix game `c`. -/
theorem computableInPolyTime_computeApproxNash :
    ComputableInPolyTime (fun p : ℕ × BimatrixCode => computeApproxNash p.1 p.2)
      (encPair encUnary encBimatrix) encWitness := by
  refine poly_eq ?_ fun p => (computeApproxNash_eq p.1 p.2).symm
  have hk : ComputableInPolyTime (fun p : ℕ × BimatrixCode => p.1)
      (encPair encUnary encBimatrix) encUnary := by fun_prop
  have hc : ComputableInPolyTime (fun p : ℕ × BimatrixCode => p.2)
      (encPair encUnary encBimatrix) encBimatrix := by fun_prop
  have hL := poly_descentGridL' hc
    (ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 3))
  have hout := poly_improvedStrategyScaled' hc poly_runDescent hL
  exact ComputableInPolyTime.ite' (poly_isNormalizedB' hc)
    (encWitness_mk_polyTime
      (poly_toRatList' (ComputableInPolyTime.fst encScaledStrat encScaledStrat |>.comp hout))
      (poly_toRatList' (ComputableInPolyTime.snd encScaledStrat encScaledStrat |>.comp hout)))
    (ComputableInPolyTime.const ({ x := [], y := [] } : StrategyPair))

/-- Fixed-`δ` MultiTape Turing-machine polynomial-time certificate for `computeApproxNashFor δ`. -/
theorem computableInPolyTime_computeApproxNashFor (δ : ℚ) :
    ComputableInPolyTime (computeApproxNashFor δ) encBimatrix encWitness :=
  poly_eq (computableInPolyTime_computeApproxNash.comp
    ((ComputableInPolyTime.const δ.den).prod ComputableInPolyTime.id'))
    fun c => (computeApproxNashFor_eq δ c).symm

/-- **Uniform Main Theorem (`main.tex:425–427`)**:
There exists a single deterministic polynomial-time algorithm (in unary `k` and binary `c`)
computing a valid rational `(1/3 + 1/(k + 1))`-approximate Nash equilibrium of every normalized
bimatrix game `c`. -/
theorem theorem_main_uniform :
    ∃ f : ℕ → BimatrixCode → StrategyPair,
      ComputableInPolyTime (fun p : ℕ × BimatrixCode => f p.1 p.2)
        (encPair encUnary encBimatrix) encWitness ∧
      ∀ (k : ℕ) {c : BimatrixCode} (hc : IsNormalizedCode c),
        have : Nonempty (Fin c.rows) := ⟨⟨0, hc.rows_pos⟩⟩
        have : Nonempty (Fin c.cols) := ⟨⟨0, hc.cols_pos⟩⟩
        let out := f k c
        out.x.length = c.rows ∧ (∀ q ∈ out.x, 0 ≤ q) ∧ out.x.sum = 1 ∧
        out.y.length = c.cols ∧ (∀ q ∈ out.y, 0 ≤ q) ∧ out.y.sum = 1 ∧
        IsApproxNash c.toGame (1 / 3 + 1 / ((k : ℝ) + 1))
          (BimatrixCode.strategyVec out.x) (BimatrixCode.strategyVec out.y) :=
  ⟨computeApproxNash, computableInPolyTime_computeApproxNash,
    fun k _ hc => computeApproxNash_correct k hc⟩

/-- **Main Theorem (`main.tex:425–427`)**:
For every real `δ > 0`, there exists a polynomial-time computable function (on a deterministic
multi-tape Turing machine) mapping every `[0, 1]`-normalized bimatrix game `c` to a valid rational
`(1/3 + δ)`-approximate Nash equilibrium `StrategyPair`. -/
theorem theorem_main {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : BimatrixCode → StrategyPair,
      ComputableInPolyTime f encBimatrix encWitness ∧
      ∀ {c : BimatrixCode} (hc : IsNormalizedCode c),
        have : Nonempty (Fin c.rows) := ⟨⟨0, hc.rows_pos⟩⟩
        have : Nonempty (Fin c.cols) := ⟨⟨0, hc.cols_pos⟩⟩
        let out := f c
        out.x.length = c.rows ∧ (∀ q ∈ out.x, 0 ≤ q) ∧ out.x.sum = 1 ∧
        out.y.length = c.cols ∧ (∀ q ∈ out.y, 0 ≤ q) ∧ out.y.sum = 1 ∧
        IsApproxNash c.toGame (1 / 3 + δ)
          (BimatrixCode.strategyVec out.x) (BimatrixCode.strategyVec out.y) := by
  obtain ⟨q, hq0, hqδ⟩ := exists_rat_btwn hδ
  refine ⟨computeApproxNashFor q, computableInPolyTime_computeApproxNashFor q, fun hc => ?_⟩
  intro _ _ _
  obtain ⟨x1, x2, x3, y1, y2, y3, ha⟩ := computeApproxNashFor_correct (Rat.cast_pos.1 hq0) hc
  exact ⟨x1, x2, x3, y1, y2, y3, ha.mono (by linarith)⟩

/-- **Theorem 1 / TS08 (`main.tex:278–280`)**:
For every real `δ > 0`, there exists a polynomial-time computable function mapping every
`[0, 1]`-normalized bimatrix game `c` to a valid rational `(0.3393 + δ)`-approximate Nash
equilibrium `StrategyPair` (strictly dominated by `theorem_main` since `1/3 < 0.3393`). -/
theorem theorem_TS08 {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : BimatrixCode → StrategyPair,
      ComputableInPolyTime f encBimatrix encWitness ∧
      ∀ {c : BimatrixCode} (hc : IsNormalizedCode c),
        have : Nonempty (Fin c.rows) := ⟨⟨0, hc.rows_pos⟩⟩
        have : Nonempty (Fin c.cols) := ⟨⟨0, hc.cols_pos⟩⟩
        let out := f c
        out.x.length = c.rows ∧ (∀ q ∈ out.x, 0 ≤ q) ∧ out.x.sum = 1 ∧
        out.y.length = c.cols ∧ (∀ q ∈ out.y, 0 ≤ q) ∧ out.y.sum = 1 ∧
        IsApproxNash c.toGame (3393 / 10000 + δ)
          (BimatrixCode.strategyVec out.x) (BimatrixCode.strategyVec out.y) := by
  obtain ⟨f, hpoly, hcorr⟩ := theorem_main hδ
  refine ⟨f, hpoly, fun hc => ?_⟩
  intro _ _ _; obtain ⟨x1, x2, x3, y1, y2, y3, ha⟩ := hcorr hc
  exact ⟨x1, x2, x3, y1, y2, y3, ha.mono (by linarith)⟩

end AlgorithmPolyTime

end Papers.arxiv_2204_11525
