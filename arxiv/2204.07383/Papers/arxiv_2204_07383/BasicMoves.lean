module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Chistov, Ruslan Magdiev, "Geodesic
   words in central extension of the Klein bottle group", arXiv:2204.07383 (v2),
   https://arxiv.org/abs/2204.07383. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07383.YoungDiagrams

import Mathlib.Tactic.Ring

/-!
# Basic Moves, Corner Algebra, and Soundness in `cK`

This module formalizes the three repaired basic moves (`EvenCastlingStep`, `DetoweringStep`,
`ClippingStep`), the vertical-fiber move `LoopCycleStep`, corner height-shift algebra,
Young-diagram degree-2 corner preservation under clipping, literal source discrepancy
counterexamples,
and soundness/symmetry of basic moves (`BasicMoveStep.symm`, `BasicMoveStep.ckEval_eq`,
`BasicMoveStep.isGeodesic`), following Oleg Chistov and Ruslan Magdiev (`arXiv:2204.07383v2`)
under standard Lean axioms.

## Main declarations

* `EvenCastlingStep`, `DetoweringStep`, `detoweringStep_tower_of_height`, `IsCornerFlipPair`,
  `ClippingStep`, `BasicMoveStep`, `LoopCycleStep`, `ExtendedBasicMoveStep`: the three
  repaired basic moves and vertical-fiber loop moves on signed words `List (Gen × Bool)`.
* `cornerHeightShift`, `same_heightShift_iff_add_eq_zero_of_odd`,
  `clippingStep_polylineHeights_shift`, `clippingStep_monotone_youngDiagram_card`:
  geometric-algebraic equivalence between odd-distance corner flips with cancelling `Δk`,
  same-direction vertical height shifts `±1`, and `±2` cell shifts on Mathlib's
  `upperMonotoneDiagram` / `lowerMonotoneDiagram` and `abcdYoungDecomposition`.
* `ckEval_evenCastling_literal_counterexample`, `ckEval_detowering_literal_counterexample`,
  `no_basicMove_at_n_zero_counterexample`: machine-checked counterexamples to literal wording
  slips in Definition 5.13(1)–(2) and the `n = 0` boundary of Theorem 2.
* `BasicMoveStep.symm`, `BasicMoveStep.length_eq`, `BasicMoveStep.ckEval_eq`,
  `BasicMoveStep.isGeodesic`, `ExtendedBasicMoveStep.isGeodesic`: soundness and symmetry of
  basic moves (Lemma 5.15).

## Source correspondence

Corresponds to `main.tex`, Subsection 5.2:
* Definition 5.13, `\label{kok}` (lines 463–580): the three basic moves (even castling,
  detowering, clipping) and Young-diagram corner preservation under clipping.
* Lemma 5.15 (lines 665–673): basic moves preserve group evaluation and geodesicity.
-/

@[expose] public section

namespace Papers.arxiv_2204_07383

/-! ### 3. The Three Basic Moves, Literal Errata Counterexamples, and Corner Algebra -/

/-- **Move 1 (Even Castling)**: commutes a single vertical generator `(.b, sb)` across `a^2` or
`a^{-2}` preserving the sign `sb` (`b^{±1} a^{±2} ↔ a^{±2} b^{±1}`), subject to free reduction of
the resulting word. -/
def EvenCastlingStep (w w' : List (Gen × Bool)) : Prop :=
  FreeGroup.IsReduced w' ∧
    ∃ (u v : List (Gen × Bool)) (sa sb : Bool),
      (w = u ++ [(.b, sb), (.a, sa), (.a, sa)] ++ v ∧
        w' = u ++ [(.a, sa), (.a, sa), (.b, sb)] ++ v) ∨
      (w = u ++ [(.a, sa), (.a, sa), (.b, sb)] ++ v ∧
        w' = u ++ [(.b, sb), (.a, sa), (.a, sa)] ++ v)

/-- **Move 2 (Detowering)**: simultaneously replaces two disjoint contiguous subwords
`[(.b, sb), (.a, sa), (.b, sb)]` and `[(.a, sa)]` in `w` with `[(.a, sa)]` and
`[(.b, sb), (.a, sa), (.b, sb)]` respectively (preserving free reduction). Because
`b^s a b^s = b^{s-1} (b a b) b^{s-1}`, this realizes every height-`s` detowering move
`b^{±s} a b^{±s} ↦ b^{±(s-1)} a b^{±(s-1)}` for all `s ≥ 1`. -/
def DetoweringStep (w w' : List (Gen × Bool)) : Prop :=
  FreeGroup.IsReduced w' ∧
    ∃ (p q r : List (Gen × Bool)) (sa sb : Bool),
      (w = p ++ [(.b, sb), (.a, sa), (.b, sb)] ++ q ++ [(.a, sa)] ++ r ∧
        w' = p ++ [(.a, sa)] ++ q ++ [(.b, sb), (.a, sa), (.b, sb)] ++ r) ∨
      (w = p ++ [(.a, sa)] ++ q ++ [(.b, sb), (.a, sa), (.b, sb)] ++ r ∧
        w' = p ++ [(.b, sb), (.a, sa), (.b, sb)] ++ q ++ [(.a, sa)] ++ r)

/-- Single corner flip moving one `b^{±1}` letter across one `a^{sa}` letter (`b a^{sa} ↔ a^{sa}
b^{-1}` or `b^{-1} a^{sa} ↔ a^{sa} b`), tagged by the signed Dehn-area change `Δk ∈ {+1, -1}`
and the vertical height shift `Δy ∈ {+1, -1}` at horizontal column `col`. -/
def cornerFlipPair : Bool → List (Gen × Bool) × List (Gen × Bool) × ℤ
  | false => ([(.b, true), (.a, true)], [(.a, true), (.b, false)], -1)
  | true => ([(.a, true), (.b, true)], [(.b, false), (.a, true)], 1)

private lemma ckLetter_at : ckLetter (.a, true) = ckA := rfl
private lemma ckLetter_af : ckLetter (.a, false) = ckA⁻¹ := rfl
private lemma ckLetter_bt : ckLetter (.b, true) = ckB := rfl
private lemma ckLetter_bf : ckLetter (.b, false) = ckB⁻¹ := rfl
private lemma kleinLetter_at : kleinLetter (.a, true) = kleinA := rfl
private lemma kleinLetter_af : kleinLetter (.a, false) = kleinA⁻¹ := rfl
private lemma kleinLetter_bt : kleinLetter (.b, true) = kleinB := rfl
private lemma kleinLetter_bf : kleinLetter (.b, false) = kleinB⁻¹ := rfl

/-- General corner-flip predicate: `(pre, post, Δk)` represents a valid local move across `(.a, sa)`
with signed central-coordinate change `Δk ∈ {1, -1}`, namely:
- `([(.b, true), (.a, sa)], [(.a, sa), (.b, false)], -1)`
- `([(.a, sa), (.b, false)], [(.b, true), (.a, sa)], 1)`
- `([(.b, false), (.a, sa)], [(.a, sa), (.b, true)], 1)`
- `([(.a, sa), (.b, true)], [(.b, false), (.a, sa)], -1)` -/
def IsCornerFlipPair (sa : Bool) (pre post : List (Gen × Bool)) (dk : ℤ) : Prop :=
  (pre = [(.b, true), (.a, sa)] ∧ post = [(.a, sa), (.b, false)] ∧ dk = -1) ∨
  (pre = [(.a, sa), (.b, false)] ∧ post = [(.b, true), (.a, sa)] ∧ dk = 1) ∨
  (pre = [(.b, false), (.a, sa)] ∧ post = [(.a, sa), (.b, true)] ∧ dk = 1) ∨
  (pre = [(.a, sa), (.b, true)] ∧ post = [(.b, false), (.a, sa)] ∧ dk = -1)

/-- Number of horizontal steps `(Gen.a, _)` in a signed word, used to measure horizontal column
positions along `w`. -/
def horizPosCount (w : List (Gen × Bool)) : ℕ :=
  (w.filter fun x ↦ x.1 == .a).length

@[simp, grind =] theorem horizPosCount_nil : horizPosCount [] = 0 := rfl
@[simp, grind =] theorem horizPosCount_append (u v : List (Gen × Bool)) :
    horizPosCount (u ++ v) = horizPosCount u + horizPosCount v := by
  simp [horizPosCount, List.filter_append]

theorem horizPosCount_def (w : List (Gen × Bool)) :
    horizPosCount w = (w.filter fun x ↦ x.1 == .a).length := rfl

@[simp, grind =] theorem horizPosCount_cons_a (sa : Bool) (w : List (Gen × Bool)) :
    horizPosCount ((.a, sa) :: w) = horizPosCount w + 1 := by
  simp [horizPosCount]

@[simp, grind =] theorem horizPosCount_cons_b (sb : Bool) (w : List (Gen × Bool)) :
    horizPosCount ((.b, sb) :: w) = horizPosCount w := by
  simp [horizPosCount]

@[simp, grind =] theorem horizPosCount_genPowWord_b (z : ℤ) :
    horizPosCount (genPowWord .b z) = 0 := by
  rw [horizPosCount_def, genPowWord_def]
  split_ifs <;> simp

private lemma horizPosCount_a_eq_one (sa : Bool) : horizPosCount [(.a, sa)] = 1 := rfl
private lemma horizPosCount_b_eq_zero (sb : Bool) : horizPosCount [(.b, sb)] = 0 := rfl

private lemma isCornerFlipPair_horizPosCount {sa : Bool} {pre post : List (Gen × Bool)} {dk : ℤ}
    (h : IsCornerFlipPair sa pre post dk) :
    horizPosCount pre = 1 ∧ horizPosCount post = 1 := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    exact ⟨rfl, rfl⟩

private lemma isCornerFlipPair_symm {sa : Bool} {pre post : List (Gen × Bool)} {dk : ℤ}
    (h : IsCornerFlipPair sa pre post dk) : IsCornerFlipPair sa post pre (-dk) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

private lemma isCornerFlipPair_ckEval {sa : Bool} {pre post : List (Gen × Bool)} {dk : ℤ}
    (h : IsCornerFlipPair sa pre post dk) :
    ckEval pre = ckT ^ (-dk) * ckEval post ∧ ckEval post = ckT ^ dk * ckEval pre := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    cases sa <;>
    simp only [ckEval_cons, ckEval_nil, mul_one, ckLetter_at, ckLetter_af, ckLetter_bt,
      ckLetter_bf] <;>
    (try rw [show -(-1 : ℤ) = 1 from rfl]) <;>
    rw [zpow_neg_one, zpow_one]
  · have h1 := ckA_inv_mul_ckB_inv
    have h2 : ckB * ckA⁻¹ = ckT * (ckA⁻¹ * ckB⁻¹) := by
      rw [h1]; calc ckB * ckA⁻¹ = (ckT * ckT⁻¹) * (ckB * ckA⁻¹) := by simp
        _ = ckT * (ckT⁻¹ * ckB * ckA⁻¹) := by group
    exact ⟨by simpa using h2, by rw [h2, ← mul_assoc]; group⟩
  · have h1 := ckA_mul_ckB_inv
    have h2 : ckB * ckA = ckT * (ckA * ckB⁻¹) := by
      rw [h1]; calc ckB * ckA = (ckT * ckT⁻¹) * (ckB * ckA) := by simp
        _ = ckT * (ckT⁻¹ * ckB * ckA) := by group
    exact ⟨by simpa using h2, by rw [h2, ← mul_assoc]; group⟩
  · have h1 := ckA_inv_mul_ckB_inv
    exact ⟨by rw [h1]; group, by
      calc ckB * ckA⁻¹ = (ckT * ckT⁻¹) * (ckB * ckA⁻¹) := by simp
        _ = ckT * (ckT⁻¹ * ckB * ckA⁻¹) := by group
        _ = ckT * (ckA⁻¹ * ckB⁻¹) := by rw [← h1]⟩
  · have h1 := ckA_mul_ckB_inv
    exact ⟨by rw [h1]; group, by
      calc ckB * ckA = (ckT * ckT⁻¹) * (ckB * ckA) := by simp
        _ = ckT * (ckT⁻¹ * ckB * ckA) := by group
        _ = ckT * (ckA * ckB⁻¹) := by rw [← h1]⟩
  · have h1 := ckA_inv_mul_ckB
    have h2 : ckB⁻¹ * ckA⁻¹ = ckT⁻¹ * (ckA⁻¹ * ckB) := by
      rw [h1]; calc ckB⁻¹ * ckA⁻¹ = (ckT⁻¹ * ckT) * (ckB⁻¹ * ckA⁻¹) := by simp
        _ = ckT⁻¹ * (ckT * ckB⁻¹ * ckA⁻¹) := by group
    exact ⟨by simpa using h2, by rw [h2, ← mul_assoc]; group⟩
  · have h1 := ckA_mul_ckB
    have h2 : ckB⁻¹ * ckA = ckT⁻¹ * (ckA * ckB) := by
      rw [h1]; calc ckB⁻¹ * ckA = (ckT⁻¹ * ckT) * (ckB⁻¹ * ckA) := by simp
        _ = ckT⁻¹ * (ckT * ckB⁻¹ * ckA) := by group
    exact ⟨by simpa using h2, by rw [h2, ← mul_assoc]; group⟩
  · have h1 := ckA_inv_mul_ckB
    exact ⟨by rw [h1]; group, by
      calc ckB⁻¹ * ckA⁻¹ = (ckT⁻¹ * ckT) * (ckB⁻¹ * ckA⁻¹) := by simp
        _ = ckT⁻¹ * (ckT * ckB⁻¹ * ckA⁻¹) := by group
        _ = ckT⁻¹ * (ckA⁻¹ * ckB) := by rw [← h1]⟩
  · have h1 := ckA_mul_ckB
    exact ⟨by rw [h1]; group, by
      calc ckB⁻¹ * ckA = (ckT⁻¹ * ckT) * (ckB⁻¹ * ckA) := by simp
        _ = ckT⁻¹ * (ckT * ckB⁻¹ * ckA) := by group
        _ = ckT⁻¹ * (ckA * ckB) := by rw [← h1]⟩

/-- **Move 3 (Clipping)**: applies two disjoint corner flips `(pre₁ ↦ post₁)` and
`(pre₂ ↦ post₂)` at horizontal column indices `x₁ = horizPosCount p` and
`x₂ = horizPosCount (p ++ pre₁ ++ q)` whose horizontal distance is odd (`Odd (x₂ - x₁ : ℤ)`),
so that their central Dehn-area shifts cancel (`dk₁ + dk₂ = 0`) and both columns shift in the same
vertical direction (`Δy = ±1`), preserving `FreeGroup.IsReduced w'`. -/
def ClippingStep (w w' : List (Gen × Bool)) : Prop :=
  FreeGroup.IsReduced w' ∧
    ∃ (p q r : List (Gen × Bool)) (sa₁ sa₂ : Bool)
      (pre₁ post₁ pre₂ post₂ : List (Gen × Bool)) (dk₁ dk₂ : ℤ),
      IsCornerFlipPair sa₁ pre₁ post₁ dk₁ ∧
      IsCornerFlipPair sa₂ pre₂ post₂ dk₂ ∧
      dk₁ + dk₂ = 0 ∧
      Odd ((horizPosCount (p ++ pre₁ ++ q) : ℤ) - (horizPosCount p : ℤ)) ∧
      w = p ++ pre₁ ++ q ++ pre₂ ++ r ∧
      w' = p ++ post₁ ++ q ++ post₂ ++ r

/-- Union of the three basic moves (`EvenCastlingStep`, `DetoweringStep`, `ClippingStep`) on
signed words `List (Gen × Bool)`. -/
def BasicMoveStep (w w' : List (Gen × Bool)) : Prop :=
  EvenCastlingStep w w' ∨ DetoweringStep w w' ∨ ClippingStep w w'

/-- Vertical-fiber (`n = 0`) cycle/commutation move: swaps `a b^k a⁻¹ ↔ a⁻¹ b^k a` using the
central square `a² ∈ Z(cK)` (`a b^k a⁻¹ = a⁻¹ (a² b^k a⁻²) a = a⁻¹ b^k a`) or commutes `b^{±1}`
across `a^{±1} b^k a^{∓1}`, used to connect distinct geodesic loops on the `n = 0` fiber. -/
def LoopCycleStep (w w' : List (Gen × Bool)) : Prop :=
  FreeGroup.IsReduced w' ∧
    ∃ (u v : List (Gen × Bool)) (k : ℤ) (sa : Bool),
      (w = u ++ [(.a, sa)] ++ genPowWord .b k ++ [(.a, !sa)] ++ v ∧
        w' = u ++ [(.a, !sa)] ++ genPowWord .b k ++ [(.a, sa)] ++ v) ∨
      (∃ sb : Bool,
        (w = u ++ [(.b, sb), (.a, sa)] ++ genPowWord .b k ++ [(.a, !sa)] ++ v ∧
          w' = u ++ [(.a, sa)] ++ genPowWord .b k ++ [(.a, !sa), (.b, sb)] ++ v) ∨
        (w = u ++ [(.a, sa)] ++ genPowWord .b k ++ [(.a, !sa), (.b, sb)] ++ v ∧
          w' = u ++ [(.b, sb), (.a, sa)] ++ genPowWord .b k ++ [(.a, !sa)] ++ v))

/-- Extended basic move relation combining the three basic moves (`BasicMoveStep`) with
`LoopCycleStep` for the `n = 0` vertical fiber. -/
def ExtendedBasicMoveStep (w w' : List (Gen × Bool)) : Prop :=
  BasicMoveStep w w' ∨ LoopCycleStep w w'

/-- Multi-height detowering compatibility: for every `s ≥ 1`, replacing a tower subword
`b^s a b^s` by `b^{s-1} a b^{s-1}` and simultaneously replacing a disjoint horizontal letter `a`
by `b a b` is a valid `DetoweringStep` whenever the output word is reduced. -/
theorem detoweringStep_tower_of_height (p q r : List (Gen × Bool)) (s : ℕ) (hs : 1 ≤ s)
    (sa sb : Bool)
    (hred : FreeGroup.IsReduced
      (p ++ List.replicate (s - 1) (.b, sb) ++ [(.a, sa)] ++
        List.replicate (s - 1) (.b, sb) ++ q ++ [(.b, sb), (.a, sa), (.b, sb)] ++ r)) :
    DetoweringStep
      (p ++ List.replicate s (.b, sb) ++ [(.a, sa)] ++ List.replicate s (.b, sb) ++
        q ++ [(.a, sa)] ++ r)
      (p ++ List.replicate (s - 1) (.b, sb) ++ [(.a, sa)] ++
        List.replicate (s - 1) (.b, sb) ++ q ++ [(.b, sb), (.a, sa), (.b, sb)] ++ r) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  refine ⟨hred, p ++ List.replicate t (.b, sb), List.replicate t (.b, sb) ++ q, r, sa, sb,
    Or.inl ⟨?_, ?_⟩⟩
  · have hmid : List.replicate (t + 1) (Gen.b, sb) ++ [(.a, sa)] ++
        List.replicate (t + 1) (Gen.b, sb) =
        List.replicate t (Gen.b, sb) ++ [(.b, sb), (.a, sa), (.b, sb)] ++
        List.replicate t (Gen.b, sb) := by
      have hr1 : List.replicate (t + 1) (Gen.b, sb) =
          List.replicate t (Gen.b, sb) ++ [(Gen.b, sb)] := List.replicate_succ'
      have hr2 : List.replicate (t + 1) (Gen.b, sb) =
          (Gen.b, sb) :: List.replicate t (Gen.b, sb) := List.replicate_succ
      conv_lhs => arg 1; arg 1; rw [hr1]
      conv_lhs => arg 2; rw [hr2]
      simp [List.append_assoc]
    calc p ++ List.replicate (t + 1) (.b, sb) ++ [(.a, sa)] ++
          List.replicate (t + 1) (.b, sb) ++ q ++ [(.a, sa)] ++ r
        = p ++ (List.replicate (t + 1) (.b, sb) ++ [(.a, sa)] ++
            List.replicate (t + 1) (.b, sb)) ++ (q ++ [(.a, sa)] ++ r) := by
          simp only [List.append_assoc]
      _ = p ++ (List.replicate t (.b, sb) ++ [(.b, sb), (.a, sa), (.b, sb)] ++
            List.replicate t (.b, sb)) ++ (q ++ [(.a, sa)] ++ r) := by rw [hmid]
      _ = p ++ List.replicate t (.b, sb) ++ [(.b, sb), (.a, sa), (.b, sb)] ++
            (List.replicate t (.b, sb) ++ q) ++ [(.a, sa)] ++ r := by
          simp only [List.append_assoc]
  · simp only [Nat.add_sub_cancel, List.append_assoc, List.cons_append, List.nil_append]

private lemma bm_getElem!_eq (L : List ℤ) {i : ℕ} (hi : i < L.length) : L[i]! = L[i] :=
  getElem!_pos L i hi

/-- Vertical height change at column `col` induced by a single corner flip with central-coordinate
change `dk ∈ {+1, -1}` (`Δy = (-1)^col * dk`). -/
def cornerHeightShift (col : ℕ) (dk : ℤ) : ℤ :=
  if Even col then dk else -dk

/-- Geometric-algebraic equivalence for `ClippingStep`: two corner flips at columns `x₁` and `x₂`
at odd horizontal distance (`Odd ((x₂ : ℤ) - x₁)`) shift the polyline heights in the same vertical
direction (`cornerHeightShift x₁ dk₁ = cornerHeightShift x₂ dk₂`) if and only if their signed
Dehn-area shifts cancel (`dk₁ + dk₂ = 0`). -/
theorem same_heightShift_iff_add_eq_zero_of_odd {x₁ x₂ : ℕ}
    (hodd : Odd ((x₂ : ℤ) - (x₁ : ℤ))) (dk₁ dk₂ : ℤ) :
    cornerHeightShift x₁ dk₁ = cornerHeightShift x₂ dk₂ ↔ dk₁ + dk₂ = 0 := by
  have hpar : Even x₁ ↔ ¬ Even x₂ := by
    rw [Int.odd_iff] at hodd
    rw [← Int.even_natCast (n := x₁), ← Int.even_natCast (n := x₂), Int.even_iff, Int.even_iff]
    omega
  by_cases hx₁ : Even x₁
  · have hx₂ : ¬ Even x₂ := hpar.mp hx₁
    simp only [cornerHeightShift, hx₁, hx₂, ↓reduceIte]; omega
  · have hx₂ : Even x₂ := Classical.not_not.mp (mt hpar.mpr hx₁)
    simp only [cornerHeightShift, hx₁, hx₂, ↓reduceIte]; omega

private lemma list_getElem_bang_append (U V : List ℤ) (i : ℕ) :
    (U ++ V)[i]! = if i < U.length then U[i]! else V[i - U.length]! := by
  induction U generalizing i with
  | nil => simp
  | cons u us ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simpa [List.length_cons, Nat.add_lt_add_iff_right, Nat.succ_sub_succ_eq_sub] using ih i'

private lemma list_getElem_bang_five (A C E : List ℤ) (b d : ℤ) (x : ℕ) :
    (A ++ [b] ++ C ++ [d] ++ E)[x]! =
      if x < A.length then A[x]!
      else if x = A.length then b
      else if x < A.length + 1 + C.length then C[x - (A.length + 1)]!
      else if x = A.length + 1 + C.length then d
      else E[x - (A.length + 1 + C.length + 1)]! := by
  simp only [List.append_assoc, list_getElem_bang_append, List.length_cons, List.length_nil]
  split_ifs
  all_goals try omega
  · have hsub : x - A.length = 0 := by omega
    simp [hsub]
  · have hsub : x - A.length = 1 + (x - (A.length + 1)) := by omega
    simp [hsub]
  · have hsub : x - A.length - 1 - C.length = 0 := by omega
    simp [hsub]
  · have hsub : x - A.length - 1 - C.length - 1 = x - (A.length + 1 + C.length + 1) := by omega
    rw [hsub]

/-- For every `1 ≤ n`, every `ClippingStep` out of a geodesic word representing `(k, m, n)` shifts
the polyline heights at two columns `x₁ < x₂` of odd distance by the same `±1` step and leaves all
other columns invariant. -/
theorem clippingStep_polylineHeights_shift {k m n : ℤ} (hn : 1 ≤ n)
    {w w' : List (Gen × Bool)}
    (hw : ckGenerators.IsGeodesic w) (heval : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩)
    (hclip : ClippingStep w w') :
    ∃ x₁ x₂ : ℕ, ∃ dy : ℤ,
      Odd ((x₂ : ℤ) - (x₁ : ℤ)) ∧ (dy = 1 ∨ dy = -1) ∧
      x₁ < (polylineHeights w).length ∧ x₂ < (polylineHeights w).length ∧
      (polylineHeights w').length = (polylineHeights w).length ∧
      (∀ x, (hx : x < (polylineHeights w').length) →
        (polylineHeights w')[x] = (polylineHeights w)[x]! +
          (if x = x₁ ∨ x = x₂ then dy else 0)) := by
  rcases hclip with ⟨hred', p, q, r, sa₁, sa₂, pre₁, post₁, pre₂, post₂, dk₁, dk₂,
    hf₁, hf₂, hdk, hodd, rfl, rfl⟩
  have hev' : ckEval (p ++ post₁ ++ q ++ post₂ ++ r) = ckNormalFormEquiv.symm ⟨k, m, n⟩ := by
    have h1 := (isCornerFlipPair_ckEval hf₁).2
    have h2 := (isCornerFlipPair_ckEval hf₂).2
    have hd : dk₁ + dk₂ = 0 := hdk
    have hc₁ := ckT_zpow_comm dk₁ (ckEval p)
    have hc₂ := ckT_zpow_comm dk₂ (ckEval (p ++ pre₁ ++ q))
    rw [← heval]
    simp only [ckEval_append, h1, h2]
    have hc' := ckT_zpow_comm dk₂ (ckEval p * ckEval pre₁ * ckEval q)
    calc ckEval p * (ckT ^ dk₁ * ckEval pre₁) * ckEval q * (ckT ^ dk₂ * ckEval pre₂) * ckEval r
        = ((ckEval p * ckT ^ dk₁) * ckEval pre₁ * ckEval q) * (ckT ^ dk₂ * ckEval pre₂) *
            ckEval r := by group
      _ = (ckT ^ dk₁ * (ckEval p * ckEval pre₁ * ckEval q) * ckT ^ dk₂) * ckEval pre₂ *
            ckEval r := by rw [← hc₁]; group
      _ = ckT ^ dk₁ * ((ckEval p * ckEval pre₁ * ckEval q) * ckT ^ dk₂) * ckEval pre₂ *
            ckEval r := by group
      _ = ckT ^ dk₁ * (ckT ^ dk₂ * (ckEval p * ckEval pre₁ * ckEval q)) * ckEval pre₂ *
            ckEval r := by rw [← hc']
      _ = (ckT ^ (dk₁ + dk₂)) *
          (ckEval p * ckEval pre₁ * ckEval q * ckEval pre₂ * ckEval r) := by
          rw [zpow_add]; group
      _ = ckEval p * ckEval pre₁ * ckEval q * ckEval pre₂ * ckEval r := by
          rw [hd, zpow_zero, one_mul]
  have hp_len := (isCornerFlipPair_horizPosCount hf₁).1
  have hp_len' := (isCornerFlipPair_horizPosCount hf₁).2
  have hq_len := (isCornerFlipPair_horizPosCount hf₂).1
  have hq_len' := (isCornerFlipPair_horizPosCount hf₂).2
  have hnoF : (.a, false) ∉ p ++ pre₁ ++ q ++ pre₂ ++ r :=
    (existsUnique_horizProfileWord_of_isGeodesic k m hn hw heval).2.1
  have hnoF' : (.a, false) ∉ p ++ post₁ ++ q ++ post₂ ++ r := by
    have hnoF_pre : (.a, false) ∉ p ∧ (.a, false) ∉ q ∧ (.a, false) ∉ r := by
      simp only [List.mem_append, not_or] at hnoF
      exact ⟨hnoF.1.1.1.1, hnoF.1.1.2, hnoF.2⟩
    have hno_post₁ : (.a, false) ∉ post₁ := by
      intro hmem
      have ha1 : sa₁ = true := by
        have hp_mem : (.a, sa₁) ∈ pre₁ := by
          rcases hf₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
        have hin : (.a, sa₁) ∈ p ++ pre₁ ++ q ++ pre₂ ++ r := by simp [hp_mem]
        cases sa₁ <;> [exact absurd hin hnoF; rfl]
      subst ha1
      rcases hf₁ with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp at hmem
    have hno_post₂ : (.a, false) ∉ post₂ := by
      intro hmem
      have ha2 : sa₂ = true := by
        have hp_mem : (.a, sa₂) ∈ pre₂ := by
          rcases hf₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
        have hin : (.a, sa₂) ∈ p ++ pre₁ ++ q ++ pre₂ ++ r := by simp [hp_mem]
        cases sa₂ <;> [exact absurd hin hnoF; rfl]
      subst ha2
      rcases hf₂ with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp at hmem
    simp [hnoF_pre.1, hnoF_pre.2.1, hnoF_pre.2.2, hno_post₁, hno_post₂]
  have hw_len :
      (p ++ pre₁ ++ q ++ pre₂ ++ r).length = (k + m).natAbs + k.natAbs + n.natAbs :=
    (existsUnique_horizProfileWord_of_isGeodesic k m hn hw heval).1
  have hw'_len :
      (p ++ post₁ ++ q ++ post₂ ++ r).length = (p ++ pre₁ ++ q ++ pre₂ ++ r).length := by
    have hl₁ : pre₁.length = 2 ∧ post₁.length = 2 := by
      rcases hf₁ with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
        exact ⟨rfl, rfl⟩
    have hl₂ : pre₂.length = 2 ∧ post₂.length = 2 := by
      rcases hf₂ with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
        exact ⟨rfl, rfl⟩
    simp [List.length_append, hl₁.1, hl₁.2, hl₂.1, hl₂.2]
  have hend_of_flip : ∀ (m₀ n₀ : ℤ) {sa : Bool}
      {pre post : List (Gen × Bool)} {dk : ℤ} (hf : IsCornerFlipPair sa pre post dk),
      (⟨m₀, n₀⟩ : KleinNormalForm) * kleinNormalFormEquiv (kleinEval post) =
        (⟨m₀, n₀⟩ : KleinNormalForm) * kleinNormalFormEquiv (kleinEval pre) ∧
      (∀ (hu : (.a, false) ∉ pre) (hu' : (.a, false) ∉ post),
        polylineHeightsAux m₀ n₀ post =
          [(polylineHeightsAux m₀ n₀ pre)[0]' (by
            rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            all_goals cases sa <;> [exact absurd (by simp) hu; simp]) +
            (if Even n₀ then dk else -dk)]) := by
    intro m₀ n₀ sa pre post dk hf
    have hev_pre : kleinEval post = kleinEval pre := by
      rw [← ckProj_ckEval, ← ckProj_ckEval, (isCornerFlipPair_ckEval hf).2, map_mul, map_zpow,
        ckProj_ckT, one_zpow, one_mul]
    refine ⟨by rw [hev_pre], fun hu hu' ↦ ?_⟩
    have hsa : sa = true := by
      by_contra hfalse
      have hs : sa = false := Bool.eq_false_iff.mpr hfalse
      subst hs
      rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        exact hu (by simp)
    subst hsa
    rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      by_cases hn₀ : Even n₀ <;>
        simp [ gridStepSign_def, hn₀, sub_eq_add_neg]
  have hlen_aux : ∀ (L : List (Gen × Bool)) (m₀ n₀ : ℤ),
      (polylineHeightsAux m₀ n₀ L).length = horizPosCount L := by
    intro L; induction L with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro m₀ n₀
      rcases x with ⟨_ | _, _ | _⟩ <;>
        simp [ horizPosCount, ih]
  have hlen_pre : (polylineHeights (p ++ pre₁ ++ q ++ pre₂ ++ r)).length =
      horizPosCount p + 1 + horizPosCount q + 1 + horizPosCount r := by
    rw [polylineHeights_def, hlen_aux, horizPosCount_append, horizPosCount_append,
      horizPosCount_append, horizPosCount_append, hp_len, hq_len]
  have hlen_post : (polylineHeights (p ++ post₁ ++ q ++ post₂ ++ r)).length =
      (polylineHeights (p ++ pre₁ ++ q ++ pre₂ ++ r)).length := by
    rw [polylineHeights_def, polylineHeights_def, hlen_aux, hlen_aux, horizPosCount_append,
      horizPosCount_append, horizPosCount_append, horizPosCount_append,
      horizPosCount_append, horizPosCount_append, horizPosCount_append, horizPosCount_append,
      hp_len, hp_len', hq_len, hq_len']
  set x₁ := horizPosCount p
  set x₂ := horizPosCount (p ++ pre₁ ++ q)
  have hx₂_eq : x₂ = x₁ + 1 + horizPosCount q := by
    simp only [x₁, x₂, horizPosCount_append, hp_len]
  have hx₁_lt : x₁ < (polylineHeights (p ++ pre₁ ++ q ++ pre₂ ++ r)).length := by
    rw [hlen_pre]; omega
  have hx₂_lt : x₂ < (polylineHeights (p ++ pre₁ ++ q ++ pre₂ ++ r)).length := by
    rw [hlen_pre, hx₂_eq]; omega
  have hend_same1 : ∀ m₀ n₀ : ℤ,
      (⟨m₀, n₀⟩ : KleinNormalForm) * kleinNormalFormEquiv (kleinEval post₁) =
        (⟨m₀, n₀⟩ : KleinNormalForm) * kleinNormalFormEquiv (kleinEval pre₁) := by
    intro m₀ n₀; exact (hend_of_flip m₀ n₀ hf₁).1
  have hend_same2 : ∀ m₀ n₀ : ℤ,
      (⟨m₀, n₀⟩ : KleinNormalForm) * kleinNormalFormEquiv (kleinEval post₂) =
        (⟨m₀, n₀⟩ : KleinNormalForm) * kleinNormalFormEquiv (kleinEval pre₂) := by
    intro m₀ n₀; exact (hend_of_flip m₀ n₀ hf₂).1
  set ptP := (⟨0, 0⟩ : KleinNormalForm) * kleinNormalFormEquiv (kleinEval p)
  set ptPre1 := ptP * kleinNormalFormEquiv (kleinEval pre₁)
  set ptQ := ptPre1 * kleinNormalFormEquiv (kleinEval q)
  set ptPre2 := ptQ * kleinNormalFormEquiv (kleinEval pre₂)
  have hptPost1 : ptP * kleinNormalFormEquiv (kleinEval post₁) = ptPre1 := hend_same1 ptP.m ptP.n
  have hptPost2 : ptQ * kleinNormalFormEquiv (kleinEval post₂) = ptPre2 := hend_same2 ptQ.m ptQ.n
  have hL_pre : polylineHeights (p ++ pre₁ ++ q ++ pre₂ ++ r) =
      polylineHeightsAux 0 0 p ++
      polylineHeightsAux ptP.m ptP.n pre₁ ++
      polylineHeightsAux ptPre1.m ptPre1.n q ++
      polylineHeightsAux ptQ.m ptQ.n pre₂ ++
      polylineHeightsAux ptPre2.m ptPre2.n r := by
    rw [polylineHeights_def]
    simp only [List.append_assoc]
    rw [polylineHeightsAux_append, polylineHeightsAux_append, polylineHeightsAux_append,
      polylineHeightsAux_append]
  have hL_post : polylineHeights (p ++ post₁ ++ q ++ post₂ ++ r) =
      polylineHeightsAux 0 0 p ++
      polylineHeightsAux ptP.m ptP.n post₁ ++
      polylineHeightsAux ptPre1.m ptPre1.n q ++
      polylineHeightsAux ptQ.m ptQ.n post₂ ++
      polylineHeightsAux ptPre2.m ptPre2.n r := by
    rw [polylineHeights_def]
    simp only [List.append_assoc]
    rw [polylineHeightsAux_append, polylineHeightsAux_append, polylineHeightsAux_append,
      polylineHeightsAux_append]
    have e2 : (⟨ptP.m, ptP.n⟩ : KleinNormalForm) * kleinNormalFormEquiv (kleinEval post₁) =
        ptPre1 := hptPost1
    have e4 : (⟨ptQ.m, ptQ.n⟩ : KleinNormalForm) * kleinNormalFormEquiv (kleinEval post₂) =
        ptPre2 := hptPost2
    rw [e2, e4]
  have hno_pre1 : (.a, false) ∉ pre₁ := fun h ↦ hnoF (by simp [h])
  have hno_post1 : (.a, false) ∉ post₁ := fun h ↦ hnoF' (by simp [h])
  have hno_pre2 : (.a, false) ∉ pre₂ := fun h ↦ hnoF (by simp [h])
  have hno_post2 : (.a, false) ∉ post₂ := fun h ↦ hnoF' (by simp [h])
  have hdiff1 := (hend_of_flip ptP.m ptP.n hf₁).2 hno_pre1 hno_post1
  have hdiff2 := (hend_of_flip ptQ.m ptQ.n hf₂).2 hno_pre2 hno_post2
  have hn_ptP : ptP.n = (horizPosCount p : ℤ) := by
    clear * - hnoF
    have hnoF_p : (.a, false) ∉ p := fun h ↦ hnoF (by simp [h])
    have hg : ∀ (L : List (Gen × Bool)), (.a, false) ∉ L →
        (kleinNormalFormEquiv (kleinEval L)).n = (horizPosCount L : ℤ) := by
      intro L hL; induction L with
      | nil => simp
      | cons x xs ih =>
        have hxs : (.a, false) ∉ xs := fun h ↦ hL (List.mem_cons_of_mem _ h)
        rcases x with ⟨_ | _, _ | _⟩
        · exact absurd List.mem_cons_self hL
        · simp [kleinEval_cons, kleinLetter_at, horizPosCount, ih hxs]; omega
        · simp [kleinEval_cons, kleinLetter_bf, horizPosCount, ih hxs]
        · simp [kleinEval_cons, kleinLetter_bt, horizPosCount, ih hxs]
    have := hg p hnoF_p
    simpa [ptP] using this
  have hn_ptQ : ptQ.n = (horizPosCount (p ++ pre₁ ++ q) : ℤ) := by
    have hnoF_pq : (.a, false) ∉ p ++ pre₁ ++ q := fun h ↦ hnoF (by simp_all)
    have hg : ∀ (L : List (Gen × Bool)), (.a, false) ∉ L →
        (kleinNormalFormEquiv (kleinEval L)).n = (horizPosCount L : ℤ) := by
      intro L hL; induction L with
      | nil => simp
      | cons x xs ih =>
        have hxs : (.a, false) ∉ xs := fun h ↦ hL (List.mem_cons_of_mem _ h)
        rcases x with ⟨_ | _, _ | _⟩
        · exact absurd List.mem_cons_self hL
        · simp [kleinEval_cons, kleinLetter_at, horizPosCount, ih hxs]; omega
        · simp [kleinEval_cons, kleinLetter_bf, horizPosCount, ih hxs]
        · simp [kleinEval_cons, kleinLetter_bt, horizPosCount, ih hxs]
    have hq_eq : ptQ = (⟨0, 0⟩ : KleinNormalForm) *
        kleinNormalFormEquiv (kleinEval (p ++ pre₁ ++ q)) := by
      simp only [ptQ, ptPre1, ptP, kleinEval_append, map_mul, mul_assoc]
    rw [hq_eq]
    simpa using hg (p ++ pre₁ ++ q) hnoF_pq
  have hshift_eq : (if Even ptP.n then dk₁ else -dk₁) = (if Even ptQ.n then dk₂ else -dk₂) := by
    rw [hn_ptP, hn_ptQ]
    have hpar : Even (horizPosCount p : ℤ) ↔ ¬ Even (horizPosCount (p ++ pre₁ ++ q) : ℤ) := by
      clear * - hodd
      rw [Int.odd_iff] at hodd
      rw [Int.even_iff, Int.even_iff]; omega
    by_cases hp_ev : Even (horizPosCount p : ℤ)
    · have hq_ev : ¬ Even (horizPosCount (p ++ pre₁ ++ q) : ℤ) := hpar.mp hp_ev
      simp only [hp_ev, hq_ev, ↓reduceIte]; omega
    · have hq_ev : Even (horizPosCount (p ++ pre₁ ++ q) : ℤ) :=
        Classical.not_not.mp (mt hpar.mpr hp_ev)
      simp only [hp_ev, hq_ev, ↓reduceIte]; omega
  set dy := if Even ptP.n then dk₁ else -dk₁
  have hdy : dy = 1 ∨ dy = -1 := by
    have hdk1 : dk₁ = 1 ∨ dk₁ = -1 := by
      rcases hf₁ with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
    dsimp only [dy]
    split_ifs <;> omega
  refine ⟨x₁, x₂, dy, by simpa [x₁, x₂] using hodd, hdy, hx₁_lt, hx₂_lt, hlen_post, ?_⟩
  intro x hx
  have hx_pre : x < (polylineHeights (p ++ pre₁ ++ q ++ pre₂ ++ r)).length := by omega
  have hlen1 : (polylineHeightsAux ptP.m ptP.n pre₁).length = 1 := by
    rw [hlen_aux, hp_len]
  have hlen2 : (polylineHeightsAux ptQ.m ptQ.n pre₂).length = 1 := by
    rw [hlen_aux, hq_len]
  have hlenP : (polylineHeightsAux 0 0 p).length = x₁ := hlen_aux p 0 0
  have hlenQ : (polylineHeightsAux ptPre1.m ptPre1.n q).length = horizPosCount q := hlen_aux q _ _
  have hsingle : ∀ (L : List ℤ) (h : L.length = 1), L = [L[0]'(by omega)] := by
    intro L hL; cases L with
    | nil => simp at hL
    | cons a tl => cases tl with | nil => rfl | cons _ _ => simp at hL
  have hs1 := hsingle _ hlen1
  have hs2 := hsingle _ hlen2
  rw [← bm_getElem!_eq (polylineHeights (p ++ post₁ ++ q ++ post₂ ++ r)) hx, hL_pre, hL_post]
  set A := polylineHeightsAux 0 0 p
  set B := polylineHeightsAux ptP.m ptP.n pre₁
  set C := polylineHeightsAux ptPre1.m ptPre1.n q
  set D := polylineHeightsAux ptQ.m ptQ.n pre₂
  set E := polylineHeightsAux ptPre2.m ptPre2.n r
  have hB' : polylineHeightsAux ptP.m ptP.n post₁ = [B[0]'(by omega) + dy] := by
    simpa [B, dy] using hdiff1
  have hD' : polylineHeightsAux ptQ.m ptQ.n post₂ = [D[0]'(by omega) + dy] := by
    simpa [D, dy, hshift_eq] using hdiff2
  rw [hB', hD']
  have hpre_eq : A ++ B ++ C ++ D ++ E =
      A ++ [B[0]'(by omega)] ++ C ++ [D[0]'(by omega)] ++ E := by
    rw [← hs1, ← hs2]
  have hlt_pre : x < (A ++ [B[0]'(by omega)] ++ C ++ [D[0]'(by omega)] ++ E).length := by
    rw [← hpre_eq, ← hL_pre]; exact hx_pre
  have hx_lt_post :
      x < (A ++ [B[0]'(by omega) + dy] ++ C ++ [D[0]'(by omega) + dy] ++ E).length := by
    simp only [List.length_append, List.length_singleton] at hlt_pre ⊢; exact hlt_pre
  have hx₂_val : A.length + 1 + C.length = x₂ := by rw [hx₂_eq, hlenP, hlenQ]
  rw [hpre_eq, list_getElem_bang_five A C E (B[0] + dy) (D[0] + dy) x,
    list_getElem_bang_five A C E B[0] D[0] x]
  split_ifs <;> simp only [hlenP] at * <;> omega

/-! ### 4. Literal Source Discrepancy Counterexamples -/

/-- Counterexample to sign-inverting even castling (`b^{±} a^2 ↦ a^2 b^{∓}`): `b a^2` evaluates to
`(0, 1, 2)` while `a^2 b^{-1}` evaluates to `(0, -1, 2) ≠ (0, 1, 2)`, whereas `a^2 b` evaluates to
`(0, 1, 2)` and both `b a^2` and `a^2 b` are geodesic. -/
theorem ckEval_evenCastling_literal_counterexample :
    ckEval [(.b, true), (.a, true), (.a, true)] = ckNormalFormEquiv.symm ⟨0, 1, 2⟩ ∧
      ckEval [(.a, true), (.a, true), (.b, false)] = ckNormalFormEquiv.symm ⟨0, -1, 2⟩ ∧
      ckEval [(.b, true), (.a, true), (.a, true)] ≠
        ckEval [(.a, true), (.a, true), (.b, false)] ∧
      ckEval [(.b, true), (.a, true), (.a, true)] =
        ckEval [(.a, true), (.a, true), (.b, true)] ∧
      ckGenerators.IsGeodesic [(.b, true), (.a, true), (.a, true)] ∧
      ckGenerators.IsGeodesic [(.a, true), (.a, true), (.b, true)] := by
  have h1 : ckEval [(.b, true), (.a, true), (.a, true)] = ckNormalFormEquiv.symm ⟨0, 1, 2⟩ := by
    apply ckNormalFormEquiv.injective
    simp only [ckEval_cons, ckEval_nil, mul_one, ckLetter_at, ckLetter_bt, map_mul,
      ckNormalFormEquiv_symm_apply, zpow_ofNat, pow_zero, pow_one, one_mul,
      ckNormalFormEquiv_ckB, map_pow, ckNormalFormEquiv_ckA]
    decide
  have h2 : ckEval [(.a, true), (.a, true), (.b, false)] = ckNormalFormEquiv.symm ⟨0, -1, 2⟩ := by
    apply ckNormalFormEquiv.injective
    simp only [ckEval_cons, ckEval_nil, mul_one, ckLetter_at, ckLetter_bf, map_mul,
      Int.reduceNeg, ckNormalFormEquiv_symm_apply, zpow_ofNat, pow_zero, zpow_neg, pow_one,
      one_mul, map_inv, ckNormalFormEquiv_ckB, map_pow, ckNormalFormEquiv_ckA]
    decide
  have h3 : ckEval [(.b, true), (.a, true), (.a, true)] ≠
      ckEval [(.a, true), (.a, true), (.b, false)] := by
    intro h; rw [h1, h2] at h
    have heq := ckNormalFormEquiv.symm.injective h
    revert heq; decide
  have h4 : ckEval [(.b, true), (.a, true), (.a, true)] =
      ckEval [(.a, true), (.a, true), (.b, true)] := by
    apply ckNormalFormEquiv.injective
    simp only [ckEval_cons, ckEval_nil, mul_one, ckLetter_at, ckLetter_bt, map_mul,
      ckNormalFormEquiv_ckA, ckNormalFormEquiv_ckB]
    decide
  have hg1 : ckGenerators.IsGeodesic [(.b, true), (.a, true), (.a, true)] := by
    rw [ckGenerators_isGeodesic_iff, h1, wordLength_ckSymmGenSet_eq,
      ckNormalFormEquiv.apply_symm_apply, ckWordLengthFormula_of_n_ne_zero 0 1 (by omega)]
    decide
  have hg2 : ckGenerators.IsGeodesic [(.a, true), (.a, true), (.b, true)] := by
    rw [ckGenerators_isGeodesic_iff, ← h4, h1, wordLength_ckSymmGenSet_eq,
      ckNormalFormEquiv.apply_symm_apply, ckWordLengthFormula_of_n_ne_zero 0 1 (by omega)]
    decide
  exact ⟨h1, h2, h3, h4, hg1, hg2⟩

/-- Counterexample to asymmetric detowering (`w_0 = b^{±x} a b^{∓x}` for `x ≤ 0`): at `x = -1`,
`b a b^{-1} a` is geodesic and represents `(-1, 2, 2)`, whereas replacing `w_0 = b a b^{-1}` by
`a` and `w_1 = a` by `b a b` produces `a b a b`, which evaluates to `(1, 0, 2) ≠ (-1, 2, 2)`. -/
theorem ckEval_detowering_literal_counterexample :
    ckEval [(.b, true), (.a, true), (.b, false), (.a, true)] =
        ckNormalFormEquiv.symm ⟨-1, 2, 2⟩ ∧
      ckGenerators.IsGeodesic [(.b, true), (.a, true), (.b, false), (.a, true)] ∧
      ckEval [(.a, true), (.b, true), (.a, true), (.b, true)] =
        ckNormalFormEquiv.symm ⟨1, 0, 2⟩ ∧
      ckEval [(.b, true), (.a, true), (.b, false), (.a, true)] ≠
        ckEval [(.a, true), (.b, true), (.a, true), (.b, true)] := by
  have h1 : ckEval [(.b, true), (.a, true), (.b, false), (.a, true)] =
      ckNormalFormEquiv.symm ⟨-1, 2, 2⟩ := by
    apply ckNormalFormEquiv.injective
    simp only [ckEval_cons, ckEval_nil, mul_one, ckLetter_at, ckLetter_bt, ckLetter_bf,
      map_mul, Int.reduceNeg, ckNormalFormEquiv_symm_apply, zpow_neg, zpow_ofNat, pow_one,
      map_inv, ckNormalFormEquiv_ckT, map_pow, ckNormalFormEquiv_ckB, ckNormalFormEquiv_ckA]
    decide
  have hg1 : ckGenerators.IsGeodesic [(.b, true), (.a, true), (.b, false), (.a, true)] := by
    rw [ckGenerators_isGeodesic_iff, h1, wordLength_ckSymmGenSet_eq,
      ckNormalFormEquiv.apply_symm_apply, ckWordLengthFormula_of_n_ne_zero (-1) 2 (by omega)]
    decide
  have h2 : ckEval [(.a, true), (.b, true), (.a, true), (.b, true)] =
      ckNormalFormEquiv.symm ⟨1, 0, 2⟩ := by
    apply ckNormalFormEquiv.injective
    simp only [ckEval_cons, ckEval_nil, mul_one, ckLetter_at, ckLetter_bt, map_mul,
      ckNormalFormEquiv_symm_apply, zpow_ofNat, pow_one, pow_zero, ckNormalFormEquiv_ckT,
      map_pow, ckNormalFormEquiv_ckA, ckNormalFormEquiv_ckB]
    decide
  have hne : ckEval [(.b, true), (.a, true), (.b, false), (.a, true)] ≠
      ckEval [(.a, true), (.b, true), (.a, true), (.b, true)] := by
    intro h; rw [h1, h2] at h
    have heq := ckNormalFormEquiv.symm.injective h
    revert heq; decide
  exact ⟨h1, hg1, h2, hne⟩

/-- Counterexample to basic-move connectivity at `n = 0` (`(1, 0, 0)`): `b a b a^{-1}` and
`a b a^{-1} b` are distinct geodesic representatives of `(1, 0, 0)`, yet no `BasicMoveStep` applies
to `b a b a^{-1}` (since it contains no `a^2`/`a^{-2}`, has only one `a` and one `a^{-1}` for
detowering, and its only `b a` / `a b` flip pair cannot preserve `k` while avoiding `a a^{-1}`
reduction). -/
theorem no_basicMove_at_n_zero_counterexample :
    let w₁ : List (Gen × Bool) := [(.b, true), (.a, true), (.b, true), (.a, false)]
    let w₂ : List (Gen × Bool) := [(.a, true), (.b, true), (.a, false), (.b, true)]
    ckEval w₁ = ckNormalFormEquiv.symm ⟨1, 0, 0⟩ ∧
      ckEval w₂ = ckNormalFormEquiv.symm ⟨1, 0, 0⟩ ∧
      w₁ ≠ w₂ ∧
      ckGenerators.IsGeodesic w₁ ∧
      ckGenerators.IsGeodesic w₂ ∧
      ¬ ∃ w', BasicMoveStep w₁ w' := by
  intro w₁ w₂
  have h1 : ckEval w₁ = ckNormalFormEquiv.symm ⟨1, 0, 0⟩ := by
    apply ckNormalFormEquiv.injective
    simp only [w₁, ckEval_cons, ckEval_nil, mul_one, ckLetter_at, ckLetter_af, ckLetter_bt,
      map_mul, map_inv, ckNormalFormEquiv_ckB, ckNormalFormEquiv_ckA,
      ckNormalFormEquiv_symm_apply, zpow_ofNat, pow_one, pow_zero, ckNormalFormEquiv_ckT]
    decide
  have h2 : ckEval w₂ = ckNormalFormEquiv.symm ⟨1, 0, 0⟩ := by
    apply ckNormalFormEquiv.injective
    simp only [w₂, ckEval_cons, ckEval_nil, mul_one, ckLetter_at, ckLetter_af, ckLetter_bt,
      map_mul, map_inv, ckNormalFormEquiv_ckB, ckNormalFormEquiv_ckA,
      ckNormalFormEquiv_symm_apply, zpow_ofNat, pow_one, pow_zero, ckNormalFormEquiv_ckT]
    decide
  have hne : w₁ ≠ w₂ := by decide
  have hg1 : ckGenerators.IsGeodesic w₁ := by
    rw [ckGenerators_isGeodesic_iff, h1, wordLength_ckSymmGenSet_eq,
      ckNormalFormEquiv.apply_symm_apply, ckWordLengthFormula_of_n_zero (by omega) 0]
    decide
  have hg2 : ckGenerators.IsGeodesic w₂ := by
    rw [ckGenerators_isGeodesic_iff, h2, wordLength_ckSymmGenSet_eq,
      ckNormalFormEquiv.apply_symm_apply, ckWordLengthFormula_of_n_zero (by omega) 0]
    decide
  refine ⟨h1, h2, hne, hg1, hg2, ?_⟩
  rintro ⟨w', heven | hdet | hclip⟩
  · rcases heven with ⟨_, u, v, sa, sb, ⟨hw, _⟩ | ⟨hw, _⟩⟩ <;>
    · have hlen := congrArg List.length hw
      simp only [w₁, List.length_append, List.length_cons, List.length_nil] at hlen
      rcases u with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;>
        [ (cases v <;> simp [w₁] at hlen hw);
          (cases v <;> simp [w₁] at hlen hw);
          (simp at hlen; omega) ]
  · rcases hdet with ⟨_, p, q, r, sa, sb, ⟨hw, _⟩ | ⟨hw, _⟩⟩ <;>
    · have hlen := congrArg List.length hw
      simp only [w₁, List.length_append, List.length_cons, List.length_nil] at hlen
      have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
      have hq : q = [] := List.length_eq_zero_iff.mp (by omega)
      have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
      subst hp hq hr
      cases sa <;> cases sb <;> simp [w₁] at hw
  · rcases hclip with ⟨hred', p, q, r, sa₁, sa₂, pre₁, post₁, pre₂, post₂, dk₁, dk₂,
      hf₁, hf₂, hdk, hodd, hw, rfl⟩
    have hlen₁ : pre₁.length = 2 := by
      rcases hf₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
    have hlen₂ : pre₂.length = 2 := by
      rcases hf₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
    have hlen := congrArg List.length hw
    simp only [w₁, List.length_append, List.length_cons, List.length_nil, hlen₁, hlen₂] at hlen
    have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
    have hq : q = [] := List.length_eq_zero_iff.mp (by omega)
    have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst hp hq hr
    simp only [List.nil_append, List.append_nil] at hw
    have hpre1_eq : pre₁ = [(.b, true), (.a, true)] := by
      have ht := congrArg (List.take 2) hw
      rw [List.take_left' hlen₁] at ht
      simpa [w₁] using ht.symm
    have hpre2_eq : pre₂ = [(.b, true), (.a, false)] := by
      have hd := congrArg (List.drop 2) hw
      rw [List.drop_left' hlen₁] at hd
      simpa [w₁] using hd.symm
    have hdk1_val : dk₁ = -1 := by
      rw [hpre1_eq] at hf₁
      rcases hf₁ with ⟨_, _, rfl⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ <;>
        [rfl; cases hbad; cases hbad; cases hbad]
    have hdk2_val : dk₂ = -1 := by
      rw [hpre2_eq] at hf₂
      rcases hf₂ with ⟨_, _, rfl⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ <;>
        [rfl; cases hbad; cases hbad; cases hbad]
    omega

/-! ### 5. Soundness (Lemma 5.15), Symmetry, and `YoungDiagram` Clipping Preservation -/

private theorem evenCastlingStep_symm {w w' : List (Gen × Bool)}
    (hred : FreeGroup.IsReduced w) (h : EvenCastlingStep w w') : EvenCastlingStep w' w := by
  rcases h with ⟨_, u, v, sa, sb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨hred, u, v, sa, sb, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨hred, u, v, sa, sb, Or.inl ⟨rfl, rfl⟩⟩

private theorem detoweringStep_symm {w w' : List (Gen × Bool)}
    (hred : FreeGroup.IsReduced w) (h : DetoweringStep w w') : DetoweringStep w' w := by
  rcases h with ⟨_, p, q, r, sa, sb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨hred, p, q, r, sa, sb, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨hred, p, q, r, sa, sb, Or.inl ⟨rfl, rfl⟩⟩

private theorem clippingStep_symm {w w' : List (Gen × Bool)}
    (hred : FreeGroup.IsReduced w) (h : ClippingStep w w') : ClippingStep w' w := by
  rcases h with ⟨_, p, q, r, sa₁, sa₂, pre₁, post₁, pre₂, post₂, dk₁, dk₂,
    hf₁, hf₂, hdk, hodd, rfl, rfl⟩
  have h1 := isCornerFlipPair_horizPosCount hf₁
  have hodd' : Odd ((horizPosCount (p ++ post₁ ++ q) : ℤ) - (horizPosCount p : ℤ)) := by
    simpa [h1.1, h1.2] using hodd
  exact ⟨hred, p, q, r, sa₁, sa₂, post₁, pre₁, post₂, pre₂, -dk₁, -dk₂,
    isCornerFlipPair_symm hf₁, isCornerFlipPair_symm hf₂, by omega, hodd', rfl, rfl⟩

/-- Every `BasicMoveStep` is reversible when the starting word `w` is freely reduced. -/
theorem BasicMoveStep.symm {w w' : List (Gen × Bool)} (hred : FreeGroup.IsReduced w)
    (h : BasicMoveStep w w') : BasicMoveStep w' w := by
  rcases h with h1 | h2 | h3
  · exact Or.inl (evenCastlingStep_symm hred h1)
  · exact Or.inr (Or.inl (detoweringStep_symm hred h2))
  · exact Or.inr (Or.inr (clippingStep_symm hred h3))

/-- Every `BasicMoveStep` preserves word length. -/
theorem BasicMoveStep.length_eq {w w' : List (Gen × Bool)} (h : BasicMoveStep w w') :
    w'.length = w.length := by
  rcases h with ⟨_, u, v, sa, sb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨_, p, q, r, sa, sb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨_, p, q, r, sa₁, sa₂, pre₁, post₁, pre₂, post₂, dk₁, dk₂, hf₁, hf₂, _, _, rfl, rfl⟩
  · simp [List.length_append]
  · simp [List.length_append]
  · simp [List.length_append]; omega
  · simp [List.length_append]; omega
  · have hl₁ : pre₁.length = 2 ∧ post₁.length = 2 := by
      rcases hf₁ with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
        exact ⟨rfl, rfl⟩
    have hl₂ : pre₂.length = 2 ∧ post₂.length = 2 := by
      rcases hf₂ with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
        exact ⟨rfl, rfl⟩
    simp [List.length_append, hl₁.1, hl₁.2, hl₂.1, hl₂.2]

/-- Every `LoopCycleStep` preserves word length. -/
theorem LoopCycleStep.length_eq {w w' : List (Gen × Bool)} (h : LoopCycleStep w w') :
    w'.length = w.length := by
  rcases h with ⟨_, u, v, k, sa, ⟨rfl, rfl⟩ | ⟨sb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ <;>
    simp [List.length_append] <;> omega

private lemma ckEval_tower_eq (sa sb : Bool) :
    ckLetter (.b, sb) * ckLetter (.a, sa) * ckLetter (.b, sb) =
      (if sb then ckT else ckT⁻¹) * ckLetter (.a, sa) := by
  cases sa <;> cases sb <;>
    simp only [ckLetter_at, ckLetter_af, ckLetter_bt, ckLetter_bf,
      Bool.false_eq_true, ↓reduceIte]
  · simpa using ckB_zpow_mul_ckA_inv_mul_ckB_zpow (-1)
  · simpa using ckB_zpow_mul_ckA_inv_mul_ckB_zpow 1
  · simpa using ckB_zpow_mul_ckA_mul_ckB_zpow (-1)
  · simpa using ckB_zpow_mul_ckA_mul_ckB_zpow 1

/-- Every `BasicMoveStep` preserves evaluation in `CentralKleinGroup`. -/
theorem BasicMoveStep.ckEval_eq {w w' : List (Gen × Bool)} (h : BasicMoveStep w w') :
    ckEval w' = ckEval w := by
  rcases h with ⟨_, u, v, sa, sb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨_, p, q, r, sa, sb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨_, p, q, r, sa₁, sa₂, pre₁, post₁, pre₂, post₂, dk₁, dk₂, hf₁, hf₂, hdk, _, rfl, rfl⟩
  · have hcomm : ckLetter (.b, sb) * (ckLetter (.a, sa) * ckLetter (.a, sa)) =
        (ckLetter (.a, sa) * ckLetter (.a, sa)) * ckLetter (.b, sb) := by
      have hsq : ckLetter (.a, sa) * ckLetter (.a, sa) =
          if sa then ckA ^ 2 else (ckA ^ 2)⁻¹ := by
        cases sa <;> simp [ckLetter_at, ckLetter_af, sq, mul_inv_rev]
      have hmem : ckLetter (.a, sa) * ckLetter (.a, sa) ∈ Subgroup.center CentralKleinGroup := by
        rw [hsq]; cases sa
        · exact Subgroup.inv_mem _ ckA_sq_mem_center
        · exact ckA_sq_mem_center
      exact Subgroup.mem_center_iff.mp hmem _
    simp only [ckEval_append, ckEval_cons, ckEval_nil, mul_one]
    calc ckEval u * (ckLetter (.a, sa) * (ckLetter (.a, sa) * ckLetter (.b, sb))) * ckEval v
        = ckEval u * ((ckLetter (.a, sa) * ckLetter (.a, sa)) * ckLetter (.b, sb)) * ckEval v := by
            group
      _ = ckEval u * (ckLetter (.b, sb) * (ckLetter (.a, sa) * ckLetter (.a, sa))) * ckEval v := by
            rw [hcomm]
      _ = ckEval u * (ckLetter (.b, sb) * (ckLetter (.a, sa) * ckLetter (.a, sa))) * ckEval v := rfl
  · have hcomm : ckLetter (.b, sb) * (ckLetter (.a, sa) * ckLetter (.a, sa)) =
        (ckLetter (.a, sa) * ckLetter (.a, sa)) * ckLetter (.b, sb) := by
      have hsq : ckLetter (.a, sa) * ckLetter (.a, sa) =
          if sa then ckA ^ 2 else (ckA ^ 2)⁻¹ := by
        cases sa <;> simp [ckLetter_at, ckLetter_af, sq, mul_inv_rev]
      have hmem : ckLetter (.a, sa) * ckLetter (.a, sa) ∈ Subgroup.center CentralKleinGroup := by
        rw [hsq]; cases sa
        · exact Subgroup.inv_mem _ ckA_sq_mem_center
        · exact ckA_sq_mem_center
      exact Subgroup.mem_center_iff.mp hmem _
    simp only [ckEval_append, ckEval_cons, ckEval_nil, mul_one]
    calc ckEval u * (ckLetter (.b, sb) * (ckLetter (.a, sa) * ckLetter (.a, sa))) * ckEval v
        = ckEval u * ((ckLetter (.a, sa) * ckLetter (.a, sa)) * ckLetter (.b, sb)) * ckEval v := by
            rw [hcomm]
      _ = ckEval u * (ckLetter (.a, sa) * (ckLetter (.a, sa) * ckLetter (.b, sb))) * ckEval v := by
            group
  · set z := if sb then ckT else ckT⁻¹
    have hz_cent : z ∈ Subgroup.center CentralKleinGroup := by
      cases sb
      · exact Subgroup.inv_mem _ ckT_mem_center
      · exact ckT_mem_center
    have hz_comm : ∀ g, g * z = z * g := fun g ↦ Subgroup.mem_center_iff.mp hz_cent g
    have htw : ckLetter (.b, sb) * (ckLetter (.a, sa) * ckLetter (.b, sb)) =
        z * ckLetter (.a, sa) := by
      simpa [z, mul_assoc] using ckEval_tower_eq sa sb
    simp only [ckEval_append, ckEval_cons, ckEval_nil, mul_one, htw]
    calc ckEval p * ckLetter (.a, sa) * ckEval q * (z * ckLetter (.a, sa)) * ckEval r
        = ((ckEval p * ckLetter (.a, sa) * ckEval q) * z) * ckLetter (.a, sa) * ckEval r := by group
      _ = (z * (ckEval p * ckLetter (.a, sa) * ckEval q)) * ckLetter (.a, sa) * ckEval r := by
          rw [← hz_comm]
      _ = (ckEval p * z) * ckLetter (.a, sa) * ckEval q * ckLetter (.a, sa) * ckEval r := by
          calc (z * (ckEval p * ckLetter (.a, sa) * ckEval q)) * ckLetter (.a, sa) * ckEval r
              = (z * ckEval p) * ckLetter (.a, sa) * ckEval q * ckLetter (.a, sa) * ckEval r := by
                  group
            _ = (ckEval p * z) * ckLetter (.a, sa) * ckEval q * ckLetter (.a, sa) * ckEval r := by
                  rw [← hz_comm (ckEval p)]
      _ = ckEval p * (z * ckLetter (.a, sa)) * ckEval q * ckLetter (.a, sa) * ckEval r := by group
  · set z := if sb then ckT else ckT⁻¹
    have hz_cent : z ∈ Subgroup.center CentralKleinGroup := by
      cases sb
      · exact Subgroup.inv_mem _ ckT_mem_center
      · exact ckT_mem_center
    have hz_comm : ∀ g, g * z = z * g := fun g ↦ Subgroup.mem_center_iff.mp hz_cent g
    have htw : ckLetter (.b, sb) * (ckLetter (.a, sa) * ckLetter (.b, sb)) =
        z * ckLetter (.a, sa) := by
      simpa [z, mul_assoc] using ckEval_tower_eq sa sb
    simp only [ckEval_append, ckEval_cons, ckEval_nil, mul_one, htw]
    calc ckEval p * (z * ckLetter (.a, sa)) * ckEval q * ckLetter (.a, sa) * ckEval r
        = ((ckEval p * z) * ckLetter (.a, sa) * ckEval q) * ckLetter (.a, sa) * ckEval r := by group
      _ = (z * (ckEval p * ckLetter (.a, sa) * ckEval q)) * ckLetter (.a, sa) * ckEval r := by
          rw [hz_comm (ckEval p)]; group
      _ = ((ckEval p * ckLetter (.a, sa) * ckEval q) * z) * ckLetter (.a, sa) * ckEval r := by
          rw [hz_comm]
      _ = ckEval p * ckLetter (.a, sa) * ckEval q * (z * ckLetter (.a, sa)) * ckEval r := by group
  · have h1 := (isCornerFlipPair_ckEval hf₁).2
    have h2 := (isCornerFlipPair_ckEval hf₂).2
    have hc₁ := ckT_zpow_comm dk₁ (ckEval p)
    have hc₂ := ckT_zpow_comm dk₂ (ckEval p * ckEval pre₁ * ckEval q)
    simp only [ckEval_append, h1, h2]
    calc ckEval p * (ckT ^ dk₁ * ckEval pre₁) * ckEval q * (ckT ^ dk₂ * ckEval pre₂) * ckEval r
        = ((ckEval p * ckT ^ dk₁) * ckEval pre₁ * ckEval q) * (ckT ^ dk₂ * ckEval pre₂) *
            ckEval r := by group
      _ = ckT ^ dk₁ * ((ckEval p * ckEval pre₁ * ckEval q) * ckT ^ dk₂) * ckEval pre₂ *
            ckEval r := by rw [← hc₁]; group
      _ = ckT ^ dk₁ * (ckT ^ dk₂ * (ckEval p * ckEval pre₁ * ckEval q)) * ckEval pre₂ *
            ckEval r := by rw [← hc₂]
      _ = (ckT ^ (dk₁ + dk₂)) *
          (ckEval p * ckEval pre₁ * ckEval q * ckEval pre₂ * ckEval r) := by
          rw [zpow_add]; group
      _ = ckEval p * ckEval pre₁ * ckEval q * ckEval pre₂ * ckEval r := by
          rw [hdk, zpow_zero, one_mul]

/-- Every `LoopCycleStep` preserves evaluation in `CentralKleinGroup`. -/
theorem LoopCycleStep.ckEval_eq {w w' : List (Gen × Bool)} (h : LoopCycleStep w w') :
    ckEval w' = ckEval w := by
  have ha2_cent : ∀ sa : Bool,
      ckLetter (.a, sa) * ckLetter (.a, sa) ∈ Subgroup.center CentralKleinGroup := by
    intro sa
    have hsq : ckLetter (.a, sa) * ckLetter (.a, sa) =
        if sa then ckA ^ 2 else (ckA ^ 2)⁻¹ := by
      cases sa <;> simp [ckLetter_at, ckLetter_af, sq, mul_inv_rev]
    rw [hsq]; cases sa
    · exact Subgroup.inv_mem _ ckA_sq_mem_center
    · exact ckA_sq_mem_center
  have hconj : ∀ (sa : Bool) (k : ℤ),
      ckLetter (.a, sa) * ckB ^ k * ckLetter (.a, !sa) = ckT ^ k * ckB ^ (-k) := by
    intro sa k
    cases sa <;> simp only [ckLetter_at, ckLetter_af, Bool.not_false, Bool.not_true]
    · rw [ckA_inv_mul_ckB_zpow]; group
    · rw [ckA_mul_ckB_zpow]; group
  have ha_swap : ∀ (sa : Bool) (k : ℤ),
      ckLetter (.a, !sa) * ckB ^ k * ckLetter (.a, sa) =
        ckLetter (.a, sa) * ckB ^ k * ckLetter (.a, !sa) := by
    intro sa k
    have h1 := hconj sa k
    have h2 : ckLetter (.a, !sa) * ckB ^ k * ckLetter (.a, sa) = ckT ^ k * ckB ^ (-k) := by
      simpa using hconj (!sa) k
    exact h2.trans h1.symm
  have hloop_b_comm : ∀ (sb sa : Bool) (k : ℤ),
      ckLetter (.a, sa) * ckB ^ k * ckLetter (.a, !sa) * ckLetter (.b, sb) =
        ckLetter (.b, sb) * (ckLetter (.a, sa) * ckB ^ k * ckLetter (.a, !sa)) := by
    intro sb sa k
    rw [hconj sa k]
    have hbc : ckB ^ (-k) * ckLetter (.b, sb) = ckLetter (.b, sb) * ckB ^ (-k) := by
      cases sb
      · change ckB ^ (-k) * ckB⁻¹ = ckB⁻¹ * ckB ^ (-k); group
      · change ckB ^ (-k) * ckB = ckB * ckB ^ (-k); group
    calc ckT ^ k * ckB ^ (-k) * ckLetter (.b, sb)
        = ckT ^ k * (ckB ^ (-k) * ckLetter (.b, sb)) := by group
      _ = ckT ^ k * (ckLetter (.b, sb) * ckB ^ (-k)) := by rw [hbc]
      _ = (ckT ^ k * ckLetter (.b, sb)) * ckB ^ (-k) := by group
      _ = ckLetter (.b, sb) * (ckT ^ k * ckB ^ (-k)) := by
          rw [ckT_zpow_comm k (ckLetter (.b, sb))]; group
  rcases h with ⟨_, u, v, k, sa, ⟨rfl, rfl⟩ | ⟨sb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
  · simp only [ckEval_append, ckEval_cons, ckEval_nil, ckEval_genPowWord_b, mul_one]
    calc ckEval u * ckLetter (.a, !sa) * ckB ^ k * ckLetter (.a, sa) * ckEval v
        = ckEval u * (ckLetter (.a, !sa) * ckB ^ k * ckLetter (.a, sa)) * ckEval v := by group
      _ = ckEval u * (ckLetter (.a, sa) * ckB ^ k * ckLetter (.a, !sa)) * ckEval v := by
            rw [ha_swap sa k]
      _ = ckEval u * ckLetter (.a, sa) * ckB ^ k * ckLetter (.a, !sa) * ckEval v := by group
  · simp only [ckEval_append, ckEval_cons, ckEval_nil, ckEval_genPowWord_b, mul_one, ← mul_assoc]
    have hc := hloop_b_comm sb sa k
    calc ckEval u * ckLetter (.a, sa) * ckB ^ k * ckLetter (.a, !sa) * ckLetter (.b, sb) *
            ckEval v
        = ckEval u * (ckLetter (.a, sa) * ckB ^ k * ckLetter (.a, !sa) * ckLetter (.b, sb)) *
            ckEval v := by group
      _ = ckEval u * (ckLetter (.b, sb) * (ckLetter (.a, sa) * ckB ^ k * ckLetter (.a, !sa))) *
            ckEval v := by rw [hc]
      _ = ckEval u * ckLetter (.b, sb) * ckLetter (.a, sa) * ckB ^ k * ckLetter (.a, !sa) *
            ckEval v := by group
  · simp only [ckEval_append, ckEval_cons, ckEval_nil, ckEval_genPowWord_b, mul_one, ← mul_assoc]
    have hc := hloop_b_comm sb sa k
    calc ckEval u * ckLetter (.b, sb) * ckLetter (.a, sa) * ckB ^ k * ckLetter (.a, !sa) *
            ckEval v
        = ckEval u * (ckLetter (.b, sb) * (ckLetter (.a, sa) * ckB ^ k * ckLetter (.a, !sa))) *
            ckEval v := by group
      _ = ckEval u * (ckLetter (.a, sa) * ckB ^ k * ckLetter (.a, !sa) * ckLetter (.b, sb)) *
            ckEval v := by rw [← hc]
      _ = ckEval u * ckLetter (.a, sa) * ckB ^ k * ckLetter (.a, !sa) * ckLetter (.b, sb) *
            ckEval v := by group

/-- Any `BasicMoveStep` out of a geodesic word produces a geodesic word of the same length and
group element. -/
theorem BasicMoveStep.isGeodesic {w w' : List (Gen × Bool)}
    (hw : ckGenerators.IsGeodesic w) (h : BasicMoveStep w w') :
    ckGenerators.IsGeodesic w' ∧ ckEval w' = ckEval w ∧ w'.length = w.length := by
  have hev := h.ckEval_eq
  have hlen := h.length_eq
  rw [ckGenerators_isGeodesic_iff] at hw ⊢
  refine ⟨by rw [hev, hlen, hw], hev, hlen⟩

/-- Any `ExtendedBasicMoveStep` out of a geodesic word preserves geodesicity, group evaluation, and
word length. -/
theorem ExtendedBasicMoveStep.isGeodesic {w w' : List (Gen × Bool)}
    (hw : ckGenerators.IsGeodesic w) (h : ExtendedBasicMoveStep w w') :
    ckGenerators.IsGeodesic w' ∧ ckEval w' = ckEval w ∧ w'.length = w.length := by
  rcases h with hb | hl
  · exact hb.isGeodesic hw
  · have hev := hl.ckEval_eq
    have hlen := hl.length_eq
    rw [ckGenerators_isGeodesic_iff] at hw ⊢
    exact ⟨by rw [hev, hlen, hw], hev, hlen⟩

private lemma list_sum_nat_diff :
    ∀ (L₁ L₂ : List ℕ) (D : List ℤ),
      L₁.length = L₂.length → D.length = L₁.length →
      (∀ i, (hi₁ : i < L₁.length) → (hi₂ : i < L₂.length) → (hiD : i < D.length) →
        (L₂[i] : ℤ) - (L₁[i] : ℤ) = D[i]) →
      (L₂.sum : ℤ) - (L₁.sum : ℤ) = D.sum
  | [], [], [], _, _, _ => by simp
  | a :: as, b :: bs, d :: ds, h12, hD, hpt => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h12 hD
    have h0 : (b : ℤ) - (a : ℤ) = d := hpt 0 (by simp) (by simp) (by simp)
    have htl := list_sum_nat_diff as bs ds h12 hD fun i hi₁ hi₂ hiD ↦
      hpt (i + 1) (by simp; omega) (by simp; omega) (by simp; omega)
    simp only [List.sum_cons, Nat.cast_add]
    omega
  | [], _ :: _, _, h12, _, _ => by simp at h12
  | _ :: _, [], _, h12, _, _ => by simp at h12
  | _ :: _, _ :: _, [], _, hD, _ => by simp at hD

private lemma sum_map_range_two_points :
    ∀ (n x₁ x₂ : ℕ) (c : ℤ),
      x₁ < x₂ → x₂ < n →
      ((List.range n).map fun x ↦ if x = x₁ ∨ x = x₂ then c else 0).sum = 2 * c
  | 0, _, _, _, _, hx₂ => by omega
  | n + 1, x₁, x₂, c, hlt, hx₂ => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hlast : x₂ = n
    · subst hlast
      have hne1 : ∀ x ∈ List.range x₂, ¬ (x = x₂) := fun x hx h ↦ by
        rw [List.mem_range] at hx; omega
      have hsub : ((List.range x₂).map fun x ↦ if x = x₁ ∨ x = x₂ then c else 0) =
          ((List.range x₂).map fun x ↦ if x = x₁ then c else 0) :=
        List.map_congr_left fun x hx ↦ by simp [hne1 x hx]
      have h1 : ∀ m y : ℕ, y < m →
          ((List.range m).map fun x ↦ if x = y then c else 0).sum = c := by
        intro m
        induction m with
        | zero => intro _ hy; omega
        | succ m ih =>
          intro y hy
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton]
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hy) with rfl | hlt_y
          · have hzero : ((List.range y).map fun x ↦ if x = y then c else 0).sum = 0 := by
              have hcong : ((List.range y).map fun x ↦ if x = y then c else 0) =
                  (List.range y).map fun _ ↦ (0 : ℤ) :=
                List.map_congr_left fun x hx ↦ by
                  rw [List.mem_range] at hx; simp [Nat.ne_of_lt hx]
              rw [hcong]; simp
            rw [hzero]; simp
          · rw [ih y hlt_y]; simp [Nat.ne_of_gt hlt_y]
      rw [hsub, h1 x₂ x₁ hlt]
      simp; ring
    · have hx₂_lt : x₂ < n := by omega
      have hx₁_ne : n ≠ x₁ := by omega
      have hx₂_ne : n ≠ x₂ := Ne.symm hlast
      rw [sum_map_range_two_points n x₁ x₂ c hlt hx₂_lt]
      simp [hx₁_ne, hx₂_ne]

/-- Monotone-regime `YoungDiagram` preservation under `ClippingStep`: for `(k, m, n)` in the
monotone regime (`0 ≤ m`, `-m ≤ k`, `k ≤ 0`, `1 ≤ n`), any `ClippingStep w w'` out of a geodesic
word `w` produces a geodesic word `w'` whose polyline remains monotone (`SortedLE`), so both
`upperMonotoneDiagram` and `lowerMonotoneDiagram` remain genuine Mathlib `YoungDiagram`s, and the
step shifts their cell counts by `∓2` (`±1` unit corner cell at each of two columns `x₁ < x₂` of
odd horizontal distance) while yielding a distinct `abcdYoungDecomposition`. -/
theorem clippingStep_monotone_youngDiagram_card {k m n : ℤ} (hm : 0 ≤ m)
    (hk1 : -m ≤ k) (hk2 : k ≤ 0) (hn : 1 ≤ n)
    {w w' : List (Gen × Bool)}
    (hw : ckGenerators.IsGeodesic w) (heval : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩)
    (hclip : ClippingStep w w') :
    ckGenerators.IsGeodesic w' ∧
      ∃ (hsort : (polylineHeights w).SortedLE)
        (hsort' : (polylineHeights w').SortedLE)
        (x₁ x₂ : ℕ) (dy : ℤ),
        x₁ < x₂ ∧ Odd ((x₂ : ℤ) - (x₁ : ℤ)) ∧ (dy = 1 ∨ dy = -1) ∧
        ((upperMonotoneDiagram m w' hsort').card : ℤ) =
          ((upperMonotoneDiagram m w hsort).card : ℤ) - 2 * dy ∧
        ((lowerMonotoneDiagram w' hsort').card : ℤ) =
          ((lowerMonotoneDiagram w hsort).card : ℤ) + 2 * dy ∧
        abcdYoungDecomposition k m w' ≠ abcdYoungDecomposition k m w := by
  obtain ⟨hw', heval_eq, _⟩ := (BasicMoveStep.isGeodesic hw (Or.inr (Or.inr hclip)))
  have heval' : ckEval w' = ckNormalFormEquiv.symm ⟨k, m, n⟩ := heval_eq.trans heval
  have hsort := monotone_polylineHeights_of_monotone_regime hk1 hk2 hn hw heval
  have hsort' := monotone_polylineHeights_of_monotone_regime hk1 hk2 hn hw' heval'
  obtain ⟨a, b, dy, hodd_ab, hdy, ha_lt, hb_lt, hlen_eq, hpt⟩ :=
    clippingStep_polylineHeights_shift hn hw heval hclip
  have hab_ne : a ≠ b := by
    intro heq; subst heq; simp at hodd_ab
  have hbounds_w : ∀ x (hx : x < (polylineHeights w).length),
      0 ≤ (polylineHeights w)[x] ∧ (polylineHeights w)[x] ≤ m := by
    intro x hx
    have hbnd := yMin_le_polylineHeights_and_le_yMax hn hw heval x hx
    obtain ⟨_, hmid, _⟩ := yMin_yMax_regimes hm
    obtain ⟨hy0, hym⟩ := hmid ⟨hk1, hk2⟩
    omega
  have hbounds_w' : ∀ x (hx : x < (polylineHeights w').length),
      0 ≤ (polylineHeights w')[x] ∧ (polylineHeights w')[x] ≤ m := by
    intro x hx
    have hbnd := yMin_le_polylineHeights_and_le_yMax hn hw' heval' x hx
    obtain ⟨_, hmid, _⟩ := yMin_yMax_regimes hm
    obtain ⟨hy0, hym⟩ := hmid ⟨hk1, hk2⟩
    omega
  set x₁ := min a b
  set x₂ := max a b
  have hx₁₂ : x₁ < x₂ := by
    rcases lt_or_gt_of_ne hab_ne with h | h <;> simp [x₁, x₂, min_eq_left_of_lt,
      min_eq_right_of_lt, max_eq_right_of_lt, max_eq_left_of_lt, h]
  have hx₂_lt : x₂ < (polylineHeights w).length := max_lt ha_lt hb_lt
  have hodd₁₂ : Odd ((x₂ : ℤ) - (x₁ : ℤ)) := by
    rcases lt_or_gt_of_ne hab_ne with h | h
    · have h1 : x₁ = a := min_eq_left h.le
      have h2 : x₂ = b := max_eq_right h.le
      rwa [h1, h2]
    · have h1 : x₁ = b := min_eq_right h.le
      have h2 : x₂ = a := max_eq_left h.le
      rw [h1, h2, Int.odd_iff]
      rw [Int.odd_iff] at hodd_ab
      omega
  have hor_eq : ∀ x : ℕ, (x = a ∨ x = b) ↔ (x = x₁ ∨ x = x₂) := by
    intro x
    rcases lt_or_gt_of_ne hab_ne with h | h
    · simp [x₁, x₂, min_eq_left h.le, max_eq_right h.le]
    · simp [x₁, x₂, min_eq_right h.le, max_eq_left h.le, or_comm]
  have hup_diff : ((upperMonotoneDiagram m w' hsort').card : ℤ) -
      ((upperMonotoneDiagram m w hsort).card : ℤ) = -2 * dy := by
    rw [card_upperMonotoneDiagram, card_upperMonotoneDiagram]
    have hdiff := list_sum_nat_diff
      ((polylineHeights w).map fun y ↦ (m - y).toNat)
      ((polylineHeights w').map fun y ↦ (m - y).toNat)
      ((List.range (polylineHeights w).length).map fun x ↦
        if x = x₁ ∨ x = x₂ then -dy else 0)
      (by simp [hlen_eq]) (by simp) (fun i hi₁ hi₂ hiD ↦ by
        simp only [List.length_map] at hi₁ hi₂
        simp only [List.getElem_map, List.getElem_range]
        have hbw := hbounds_w i hi₁
        have hbw' := hbounds_w' i hi₂
        have hp := hpt i hi₂
        rw [bm_getElem!_eq _ hi₁] at hp
        have hite : (if i = a ∨ i = b then dy else 0) =
            (if i = x₁ ∨ i = x₂ then dy else 0) := by
          simp [hor_eq i]
        rw [hite] at hp
        split_ifs at hp ⊢ <;> omega)
    rw [hdiff, sum_map_range_two_points (polylineHeights w).length x₁ x₂ (-dy) hx₁₂ hx₂_lt]
    ring
  have hcard_w := card_upperMonotoneDiagram_add_card_lowerMonotoneDiagram
    hm hk1 hk2 hn hw heval hsort
  have hcard_w' := card_upperMonotoneDiagram_add_card_lowerMonotoneDiagram
    hm hk1 hk2 hn hw' heval' hsort'
  have hlow_eq : ((lowerMonotoneDiagram w' hsort').card : ℤ) =
      ((lowerMonotoneDiagram w hsort).card : ℤ) + 2 * dy := by
    have hcw : ((upperMonotoneDiagram m w hsort).card : ℤ) +
        ((lowerMonotoneDiagram w hsort).card : ℤ) = (n.natAbs * m.toNat : ℕ) := by
      exact_mod_cast hcard_w
    have hcw' : ((upperMonotoneDiagram m w' hsort').card : ℤ) +
        ((lowerMonotoneDiagram w' hsort').card : ℤ) = (n.natAbs * m.toNat : ℕ) := by
      exact_mod_cast hcard_w'
    omega
  have hne_w : w' ≠ w := by
    intro heq
    subst heq
    have hp := hpt a (by omega)
    rw [bm_getElem!_eq _ ha_lt] at hp
    simp only [true_or, ↓reduceIte] at hp
    rcases hdy with rfl | rfl <;> omega
  have hne_decomp : abcdYoungDecomposition k m w' ≠ abcdYoungDecomposition k m w := by
    intro hd
    exact hne_w ((geodesic_eq_iff_youngDiagrams_eq hn hw' heval' hw heval).mpr hd)
  exact ⟨hw', hsort, hsort', x₁, x₂, dy, hx₁₂, hodd₁₂, hdy, by omega, hlow_eq, hne_decomp⟩


end Papers.arxiv_2204_07383

end
