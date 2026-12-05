module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, "Cobordism
   invariants for knots with two indices", arXiv:2201.00209, https://arxiv.org/abs/2201.00209.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00209.Invariants

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Concrete Witnesses, Delta-Move Sensitivity, and Sharpness Counterexamples

This module constructs concrete parity-indexed Gauss diagram witnesses verifying the
non-triviality, coupling, $\Delta$-move sensitivity, and $c$-odd sharpness phenomena from Manturov's
*Cobordism invariants for knots with two indices* (`arXiv:2201.00209`).

## Main declarations

* `Papers.arxiv_2201_00209.remark3Witness` and
  `Papers.arxiv_2201_00209.remark3DualWitness`: explicit `c`-even knots with non-trivial
  invariants `w(D)` in `GroupD` exhibiting opposite prime couplings `(b, B')` and `(b', B)`.
* `Papers.arxiv_2201_00209.IsDeltaMoveStep`, `deltaBeforeWitness`, `deltaAfterWitness`, and
  `not_compactIndexedEquiv_deltaWitness`: cyclic over/under $\Delta$-move definition and witness
  demonstrating sensitivity of `w(D)` to the $\Delta$-move.
* `Papers.arxiv_2201_00209.coddRotationWitness` and
  `Papers.arxiv_2201_00209.coddTwinDiffWitness`: `c`-odd counterexamples showing failure of
  basepoint-rotation invariance up to `CompactWordEquiv` and `w(D) ≠ w_after(D)`.
* `Papers.arxiv_2201_00209.r3WitnessBefore_isOdd_all`,
  `Papers.arxiv_2201_00209.r3WitnessBefore_not_long_empty`,
  `Papers.arxiv_2201_00209.r3WitnessBefore_not_compact_empty`,
  `Papers.arxiv_2201_00209.r3Witness_nontrivial_wordBefore`, and
  `Papers.arxiv_2201_00209.remark3Witness_r1_r2_nontrivial`: Remark 1 odd-parity
  non-triviality and joint R1/R2/R3 non-vacuity on diagrams with non-trivial `w(D)`.

## Source correspondence

* Section 1.1 & Footnote 2: `IsDeltaMoveStep`, `deltaBeforeWitness`, `deltaAfterWitness`,
  `isDeltaMoveStep_deltaWitness`, `not_longIndexedEquiv_deltaWitness`,
  `not_compactIndexedEquiv_deltaWitness`.
* Section 2, Remark 1: `r3WitnessBefore_isOdd_all`, `r3WitnessBefore_not_long_empty`,
  `r3WitnessBefore_not_compact_empty`.
* Section 2, Remark 3: `remark3Witness`, `remark3Witness_coupling`, `remark3DualWitness`,
  `remark3DualWitness_couplings`.
* Section 2.1 & 2.3 sharpness (`c`-odd diagrams): `coddRotationWitness`, `coddTwinDiffWitness`.
-/

public section

namespace Papers.arxiv_2201_00209

open TauCeti

/-! ### Private finite-diagram constructor and word-evaluation helpers -/

private def mkDiagram (n : ℕ) (v : Fin (2 * n) → Fin n) (o : Fin (2 * n) → Bool)
    (s : Fin n → ℤˣ) (p : Fin (2 * n) → Fin (2 * n)) (par : Fin n → ZMod 2 × ZMod 2)
    (hinv : Function.Involutive p) (hne : ∀ i, p i ≠ i)
    (hvis : ∀ i j, v i = v j ↔ i = j ∨ p i = j) (hover : ∀ i, o (p i) = !o i) :
    IndexedGaussCode n where
  code :=
    { visit := v
      over := o
      sign := s
      partner := PerfectMatching.ofInvolutive hinv hne
      visit_eq_iff := fun i j => by
        rw [hvis i j, PerfectMatching.ofInvolutive_apply]
        simp only [eq_comm]
      over_partner := fun i => by
        rw [PerfectMatching.ofInvolutive_apply]
        exact hover i }
  parity := par

private theorem mkDiagram_visit {n : ℕ} {v : Fin (2 * n) → Fin n}
    {o : Fin (2 * n) → Bool} {s : Fin n → ℤˣ} {p : Fin (2 * n) → Fin (2 * n)}
    {par : Fin n → ZMod 2 × ZMod 2} {hinv : Function.Involutive p} {hne : ∀ i, p i ≠ i}
    {hvis : ∀ i j, v i = v j ↔ i = j ∨ p i = j} {hover : ∀ i, o (p i) = !o i} :
    (mkDiagram n v o s p par hinv hne hvis hover).code.visit = v := rfl

private theorem mkDiagram_over {n : ℕ} {v : Fin (2 * n) → Fin n}
    {o : Fin (2 * n) → Bool} {s : Fin n → ℤˣ} {p : Fin (2 * n) → Fin (2 * n)}
    {par : Fin n → ZMod 2 × ZMod 2} {hinv : Function.Involutive p} {hne : ∀ i, p i ≠ i}
    {hvis : ∀ i j, v i = v j ↔ i = j ∨ p i = j} {hover : ∀ i, o (p i) = !o i} :
    (mkDiagram n v o s p par hinv hne hvis hover).code.over = o := rfl

private theorem mkDiagram_sign {n : ℕ} {v : Fin (2 * n) → Fin n}
    {o : Fin (2 * n) → Bool} {s : Fin n → ℤˣ} {p : Fin (2 * n) → Fin (2 * n)}
    {par : Fin n → ZMod 2 × ZMod 2} {hinv : Function.Involutive p} {hne : ∀ i, p i ≠ i}
    {hvis : ∀ i j, v i = v j ↔ i = j ∨ p i = j} {hover : ∀ i, o (p i) = !o i} :
    (mkDiagram n v o s p par hinv hne hvis hover).code.sign = s := rfl

private theorem mkDiagram_parity {n : ℕ} {v : Fin (2 * n) → Fin n}
    {o : Fin (2 * n) → Bool} {s : Fin n → ℤˣ} {p : Fin (2 * n) → Fin (2 * n)}
    {par : Fin n → ZMod 2 × ZMod 2} {hinv : Function.Involutive p} {hne : ∀ i, p i ≠ i}
    {hvis : ∀ i j, v i = v j ↔ i = j ∨ p i = j} {hover : ∀ i, o (p i) = !o i} :
    (mkDiagram n v o s p par hinv hne hvis hover).parity = par := rfl

private theorem mkDiagram_partner_val {n : ℕ} {v : Fin (2 * n) → Fin n}
    {o : Fin (2 * n) → Bool} {s : Fin n → ℤˣ} {p : Fin (2 * n) → Fin (2 * n)}
    {par : Fin n → ZMod 2 × ZMod 2} {hinv : Function.Involutive p} {hne : ∀ i, p i ≠ i}
    {hvis : ∀ i j, v i = v j ↔ i = j ∨ p i = j} {hover : ∀ i, o (p i) = !o i}
    (i : Fin (2 * n)) :
    (mkDiagram n v o s p par hinv hne hvis hover).code.partner.val i = p i :=
  PerfectMatching.ofInvolutive_apply hinv hne i

private def rawCCount (before : Bool) {n : ℕ} (v : Fin (2 * n) → Fin n)
    (o : Fin (2 * n) → Bool) (p : Fin (2 * n) → Fin (2 * n))
    (par : Fin n → ZMod 2 × ZMod 2) (i : Fin (2 * n)) : ℕ :=
  (Finset.univ.filter fun k : Fin (2 * n) =>
    (if before then k < p i else p i < k) ∧ par (v k) = idxC ∧ o k = o i).card

private def rawLetter (before : Bool) {n : ℕ} (v : Fin (2 * n) → Fin n)
    (o : Fin (2 * n) → Bool) (p : Fin (2 * n) → Fin (2 * n))
    (par : Fin n → ZMod 2 × ZMod 2) (i : Fin (2 * n)) : Option Gen8 :=
  let pr := decide (rawCCount before v o p par i % 2 = 1)
  if par (v i) = idxA then
    some (match o i, pr with
      | false, false => .a | false, true => .a' | true, false => .A | true, true => .A')
  else if par (v i) = idxB then
    some (match o i, pr with
      | false, false => .b | false, true => .b' | true, false => .B | true, true => .B')
  else none

private def rawDihedralGen (x : Gen8) : DihedralGroup 4 × DihedralGroup 4 :=
  match x with
  | .a => (DihedralGroup.sr 0, 1)
  | .b => (DihedralGroup.sr 1, 1)
  | .a' => (DihedralGroup.sr 2, 1)
  | .b' => (DihedralGroup.sr 3, 1)
  | .A => (1, DihedralGroup.sr 0)
  | .B => (1, DihedralGroup.sr 1)
  | .A' => (1, DihedralGroup.sr 2)
  | .B' => (1, DihedralGroup.sr 3)

private theorem letterGenWith_eq_rawLetter {n : ℕ} (before : Bool) (D : IndexedGaussCode n)
    (v : Fin (2 * n) → Fin n) (o : Fin (2 * n) → Bool) (p : Fin (2 * n) → Fin (2 * n))
    (par : Fin n → ZMod 2 × ZMod 2)
    (hv : ∀ i, D.code.visit i = v i) (ho : ∀ i, D.code.over i = o i)
    (hp : ∀ i, D.code.partner.val i = p i) (hpar : ∀ c, D.parity c = par c)
    (i : Fin (2 * n)) :
    letterGenWith before D i = rawLetter before v o p par i := by
  have hcc : cCount before D i = rawCCount before v o p par i := by
    rw [cCount_def, rawCCount]
    congr 1
    ext k
    simp [hv, ho, hp, hpar]
  rw [letterGenWith_def, rawLetter, hasPrime_def, hcc]
  dsimp only
  rw [hv i, ho i, hpar (v i)]
  split_ifs <;> rfl

private theorem letterBefore_eq_gen_of_raw {n : ℕ} (D : IndexedGaussCode n)
    (v : Fin (2 * n) → Fin n) (o : Fin (2 * n) → Bool) (p : Fin (2 * n) → Fin (2 * n))
    (par : Fin n → ZMod 2 × ZMod 2)
    (hv : ∀ i, D.code.visit i = v i) (ho : ∀ i, D.code.over i = o i)
    (hp : ∀ i, D.code.partner.val i = p i) (hpar : ∀ c, D.parity c = par c)
    {i : Fin (2 * n)} {x : Gen8} (hx : rawLetter true v o p par i = some x) :
    letterBefore D i = gen x := by
  rw [letterBefore_def, letterWith_def,
    letterGenWith_eq_rawLetter true D v o p par hv ho hp hpar i, hx]
  rfl

private theorem mulEquivDihedralProd_gen_eq (x : Gen8) :
    mulEquivDihedralProd (gen x) = rawDihedralGen x := by
  cases x <;> simp [rawDihedralGen]

private theorem mulEquivDihedralProd_wordWith {n : ℕ} (before : Bool) (D : IndexedGaussCode n)
    (v : Fin (2 * n) → Fin n) (o : Fin (2 * n) → Bool) (p : Fin (2 * n) → Fin (2 * n))
    (par : Fin n → ZMod 2 × ZMod 2)
    (hv : ∀ i, D.code.visit i = v i) (ho : ∀ i, D.code.over i = o i)
    (hp : ∀ i, D.code.partner.val i = p i) (hpar : ∀ c, D.parity c = par c) :
    mulEquivDihedralProd (wordWith before D) =
      ((List.finRange (2 * n)).map fun i =>
        (rawLetter before v o p par i).elim (1, 1) rawDihedralGen).prod := by
  rw [wordWith_def, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, letterWith_def,
    letterGenWith_eq_rawLetter before D v o p par hv ho hp hpar i]
  cases rawLetter before v o p par i with
  | none => simp; rfl
  | some x => simp [mulEquivDihedralProd_gen_eq]

/-! ### Nontrivial `c`-even witnesses and opposite prime couplings -/

/-- A 4-crossing `c`-even diagram realizing a non-trivial invariant in `GroupD` and the
opposite-prime coupling `(b, B')` at its `b`-crossing. -/
def remark3Witness : IndexedGaussCode 4 :=
  mkDiagram 4 ![2, 1, 2, 3, 0, 3, 1, 0]
    ![true, false, false, false, false, true, true, true]
    (fun _ => 1) ![2, 6, 0, 5, 7, 3, 1, 4] ![idxA, idxB, idxC, idxC]
    (by intro i; revert i; decide) (by decide) (by decide) (by decide)

private theorem remark3Witness_partner (i : Fin 8) :
    remark3Witness.code.partner.val i =
      (![2, 6, 0, 5, 7, 3, 1, 4] : Fin 8 → Fin 8) i := by
  dsimp only [remark3Witness, mkDiagram]
  exact PerfectMatching.ofInvolutive_apply _ _ i

/-- `remark3Witness` is `c`-even. -/
theorem remark3Witness_isCEven : remark3Witness.IsCEven := by
  rw [IndexedGaussCode.isCEven_def, IndexedGaussCode.isParityEven_def,
    IndexedGaussCode.parityCount_eq_sum]
  decide

/-- The image of `wordBefore remark3Witness` in `DihedralGroup 4 × DihedralGroup 4` is
`(r 3, r 3)`. -/
theorem remark3Witness_wordBefore_mulEquiv :
    mulEquivDihedralProd (wordBefore remark3Witness) =
      (DihedralGroup.r 3, DihedralGroup.r 3) := by
  rw [wordBefore_eq_wordWith, mulEquivDihedralProd_wordWith true remark3Witness
    ![2, 1, 2, 3, 0, 3, 1, 0] ![true, false, false, false, false, true, true, true]
    ![2, 6, 0, 5, 7, 3, 1, 4] ![idxA, idxB, idxC, idxC]
    (fun _ => rfl) (fun _ => rfl) remark3Witness_partner (fun _ => rfl)]
  decide

/-- `wordBefore remark3Witness` is non-trivial in `GroupD`. -/
theorem remark3Witness_wordBefore_ne_one : wordBefore remark3Witness ≠ 1 := by
  intro h
  have h' := congrArg mulEquivDihedralProd h
  rw [remark3Witness_wordBefore_mulEquiv, map_one] at h'
  exact absurd h' (by decide)

/-- Because `remark3Witness` is `c`-even, `wordAfter` agrees with `wordBefore`. -/
theorem remark3Witness_wordAfter_eq_wordBefore :
    wordAfter remark3Witness = wordBefore remark3Witness :=
  (wordBefore_eq_wordAfter_of_isCEven remark3Witness_isCEven).symm

/-- At crossing `1` of `remark3Witness`, visit `1` (`b`) is coupled with visit `6` (`B'`). -/
theorem remark3Witness_coupling :
    remark3Witness.code.partner.val 1 = 6 ∧
      letterBefore remark3Witness 1 = gen .b ∧
      letterBefore remark3Witness 6 = gen .B' := by
  refine ⟨by rw [remark3Witness_partner]; rfl, ?_, ?_⟩
  · exact letterBefore_eq_gen_of_raw remark3Witness ![2, 1, 2, 3, 0, 3, 1, 0]
      ![true, false, false, false, false, true, true, true]
      ![2, 6, 0, 5, 7, 3, 1, 4] ![idxA, idxB, idxC, idxC]
      (fun _ => rfl) (fun _ => rfl) remark3Witness_partner (fun _ => rfl) (by decide)
  · exact letterBefore_eq_gen_of_raw remark3Witness ![2, 1, 2, 3, 0, 3, 1, 0]
      ![true, false, false, false, false, true, true, true]
      ![2, 6, 0, 5, 7, 3, 1, 4] ![idxA, idxB, idxC, idxC]
      (fun _ => rfl) (fun _ => rfl) remark3Witness_partner (fun _ => rfl) (by decide)

/-- `remark3Witness` is not compact-Reidemeister equivalent to the crossing-free unknot. -/
theorem remark3Witness_not_compactIndexedEquiv_empty :
    ¬ CompactIndexedEquiv ⟨4, remark3Witness.forgetBasepoint⟩
        ⟨0, IndexedGaussCode.empty.forgetBasepoint⟩ := by
  intro h
  have hc := compactWordEquiv_of_compactIndexedEquiv_forgetBasepoint h remark3Witness_isCEven
  rw [wordBefore_empty, compactWordEquiv_iff_isConj, isConj_one_left] at hc
  exact remark3Witness_wordBefore_ne_one hc

/-- A 5-crossing `c`-even diagram realizing both opposite-prime couplings `(b, B')` and
`(b', B)` simultaneously. -/
def remark3DualWitness : IndexedGaussCode 5 :=
  mkDiagram 5 ![3, 1, 0, 3, 2, 4, 2, 4, 0, 1]
    ![true, false, false, false, true, true, false, false, true, true]
    (fun _ => 1) ![3, 9, 8, 0, 6, 7, 4, 5, 2, 1] ![idxA, idxB, idxB, idxC, idxC]
    (by intro i; revert i; decide) (by decide) (by decide) (by decide)

private theorem remark3DualWitness_partner (i : Fin 10) :
    remark3DualWitness.code.partner.val i =
      (![3, 9, 8, 0, 6, 7, 4, 5, 2, 1] : Fin 10 → Fin 10) i := by
  dsimp only [remark3DualWitness, mkDiagram]
  exact PerfectMatching.ofInvolutive_apply _ _ i

/-- `remark3DualWitness` is `c`-even. -/
theorem remark3DualWitness_isCEven : remark3DualWitness.IsCEven := by
  rw [IndexedGaussCode.isCEven_def, IndexedGaussCode.isParityEven_def,
    IndexedGaussCode.parityCount_eq_sum]
  decide

/-- The image of `wordBefore remark3DualWitness` in `DihedralGroup 4 × DihedralGroup 4` is
`(sr 0, sr 2)`. -/
theorem remark3DualWitness_wordBefore_mulEquiv :
    mulEquivDihedralProd (wordBefore remark3DualWitness) =
      (DihedralGroup.sr 0, DihedralGroup.sr 2) := by
  rw [wordBefore_eq_wordWith, mulEquivDihedralProd_wordWith true remark3DualWitness
    ![3, 1, 0, 3, 2, 4, 2, 4, 0, 1]
    ![true, false, false, false, true, true, false, false, true, true]
    ![3, 9, 8, 0, 6, 7, 4, 5, 2, 1] ![idxA, idxB, idxB, idxC, idxC]
    (fun _ => rfl) (fun _ => rfl) remark3DualWitness_partner (fun _ => rfl)]
  decide

/-- `remark3DualWitness` realizes both opposite-prime couplings `(b, B')` and `(b', B)`. -/
theorem remark3DualWitness_couplings :
    (remark3DualWitness.code.partner.val 1 = 9 ∧
      letterBefore remark3DualWitness 1 = gen .b ∧
      letterBefore remark3DualWitness 9 = gen .B') ∧
    (remark3DualWitness.code.partner.val 6 = 4 ∧
      letterBefore remark3DualWitness 6 = gen .b' ∧
      letterBefore remark3DualWitness 4 = gen .B) := by
  refine ⟨⟨by rw [remark3DualWitness_partner]; rfl, ?_, ?_⟩,
    ⟨by rw [remark3DualWitness_partner]; rfl, ?_, ?_⟩⟩
  · exact letterBefore_eq_gen_of_raw remark3DualWitness ![3, 1, 0, 3, 2, 4, 2, 4, 0, 1]
      ![true, false, false, false, true, true, false, false, true, true]
      ![3, 9, 8, 0, 6, 7, 4, 5, 2, 1] ![idxA, idxB, idxB, idxC, idxC]
      (fun _ => rfl) (fun _ => rfl) remark3DualWitness_partner (fun _ => rfl) (by decide)
  · exact letterBefore_eq_gen_of_raw remark3DualWitness ![3, 1, 0, 3, 2, 4, 2, 4, 0, 1]
      ![true, false, false, false, true, true, false, false, true, true]
      ![3, 9, 8, 0, 6, 7, 4, 5, 2, 1] ![idxA, idxB, idxB, idxC, idxC]
      (fun _ => rfl) (fun _ => rfl) remark3DualWitness_partner (fun _ => rfl) (by decide)
  · exact letterBefore_eq_gen_of_raw remark3DualWitness ![3, 1, 0, 3, 2, 4, 2, 4, 0, 1]
      ![true, false, false, false, true, true, false, false, true, true]
      ![3, 9, 8, 0, 6, 7, 4, 5, 2, 1] ![idxA, idxB, idxB, idxC, idxC]
      (fun _ => rfl) (fun _ => rfl) remark3DualWitness_partner (fun _ => rfl) (by decide)
  · exact letterBefore_eq_gen_of_raw remark3DualWitness ![3, 1, 0, 3, 2, 4, 2, 4, 0, 1]
      ![true, false, false, false, true, true, false, false, true, true]
      ![3, 9, 8, 0, 6, 7, 4, 5, 2, 1] ![idxA, idxB, idxB, idxC, idxC]
      (fun _ => rfl) (fun _ => rfl) remark3DualWitness_partner (fun _ => rfl) (by decide)

/-! ### The $\Delta$-move and sensitivity of `w(D)` -/

/-- A cyclic over/under $\Delta$-move step between three crossings `c₁₂, c₁₃, c₂₃` whose parities
sum to `0`, swapping three pairwise disjoint adjacent visit pairs each having one overcrossing and
one undercrossing. -/
@[expose] def IsDeltaMoveStep {n : ℕ} (D D' : IndexedGaussCode n) : Prop :=
  ∃ (c₁₂ c₁₃ c₂₃ : Fin n) (i₁ j₁ i₂ j₂ i₃ j₃ : Fin (2 * n)),
    c₁₂ ≠ c₁₃ ∧ c₁₂ ≠ c₂₃ ∧ c₁₃ ≠ c₂₃ ∧
    j₁.val = i₁.val + 1 ∧ j₂.val = i₂.val + 1 ∧ j₃.val = i₃.val + 1 ∧
    i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
    i₁ ≠ i₃ ∧ i₁ ≠ j₃ ∧ j₁ ≠ i₃ ∧ j₁ ≠ j₃ ∧
    i₂ ≠ i₃ ∧ i₂ ≠ j₃ ∧ j₂ ≠ i₃ ∧ j₂ ≠ j₃ ∧
    ((D.code.visit i₁ = c₁₂ ∧ D.code.visit j₁ = c₁₃) ∨
      (D.code.visit i₁ = c₁₃ ∧ D.code.visit j₁ = c₁₂)) ∧
    D.code.over i₁ ≠ D.code.over j₁ ∧
    ((D.code.visit i₂ = c₁₂ ∧ D.code.visit j₂ = c₂₃) ∨
      (D.code.visit i₂ = c₂₃ ∧ D.code.visit j₂ = c₁₂)) ∧
    D.code.over i₂ ≠ D.code.over j₂ ∧
    ((D.code.visit i₃ = c₁₃ ∧ D.code.visit j₃ = c₂₃) ∨
      (D.code.visit i₃ = c₂₃ ∧ D.code.visit j₃ = c₁₃)) ∧
    D.code.over i₃ ≠ D.code.over j₃ ∧
    D.parity c₁₂ + D.parity c₁₃ + D.parity c₂₃ = 0 ∧
    D'.parity = D.parity ∧
    D'.code.sign = D.code.sign ∧
    let σ := Equiv.swap i₁ j₁ * Equiv.swap i₂ j₂ * Equiv.swap i₃ j₃
    D'.code.visit = D.code.visit ∘ σ ∧
    D'.code.over = D.code.over ∘ σ

/-- Unfolding lemma for `IsDeltaMoveStep`. -/
theorem isDeltaMoveStep_def {n : ℕ} (D D' : IndexedGaussCode n) :
    IsDeltaMoveStep D D' ↔
      ∃ (c₁₂ c₁₃ c₂₃ : Fin n) (i₁ j₁ i₂ j₂ i₃ j₃ : Fin (2 * n)),
        c₁₂ ≠ c₁₃ ∧ c₁₂ ≠ c₂₃ ∧ c₁₃ ≠ c₂₃ ∧
        j₁.val = i₁.val + 1 ∧ j₂.val = i₂.val + 1 ∧ j₃.val = i₃.val + 1 ∧
        i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
        i₁ ≠ i₃ ∧ i₁ ≠ j₃ ∧ j₁ ≠ i₃ ∧ j₁ ≠ j₃ ∧
        i₂ ≠ i₃ ∧ i₂ ≠ j₃ ∧ j₂ ≠ i₃ ∧ j₂ ≠ j₃ ∧
        ((D.code.visit i₁ = c₁₂ ∧ D.code.visit j₁ = c₁₃) ∨
          (D.code.visit i₁ = c₁₃ ∧ D.code.visit j₁ = c₁₂)) ∧
        D.code.over i₁ ≠ D.code.over j₁ ∧
        ((D.code.visit i₂ = c₁₂ ∧ D.code.visit j₂ = c₂₃) ∨
          (D.code.visit i₂ = c₂₃ ∧ D.code.visit j₂ = c₁₂)) ∧
        D.code.over i₂ ≠ D.code.over j₂ ∧
        ((D.code.visit i₃ = c₁₃ ∧ D.code.visit j₃ = c₂₃) ∨
          (D.code.visit i₃ = c₂₃ ∧ D.code.visit j₃ = c₁₃)) ∧
        D.code.over i₃ ≠ D.code.over j₃ ∧
        D.parity c₁₂ + D.parity c₁₃ + D.parity c₂₃ = 0 ∧
        D'.parity = D.parity ∧
        D'.code.sign = D.code.sign ∧
        let σ := Equiv.swap i₁ j₁ * Equiv.swap i₂ j₂ * Equiv.swap i₃ j₃
        D'.code.visit = D.code.visit ∘ σ ∧
        D'.code.over = D.code.over ∘ σ := Iff.rfl

/-- Pre-move 6-crossing `c`-even diagram realizing the cyclic `aB, bC, cA` triangle
configuration. -/
def deltaBeforeWitness : IndexedGaussCode 6 :=
  mkDiagram 6 ![0, 1, 1, 2, 2, 0, 3, 3, 4, 5, 4, 5]
    ![false, true, false, true, false, true, false, true, false, false, true, true]
    (fun _ => 1) ![5, 2, 1, 4, 3, 0, 7, 6, 10, 11, 8, 9]
    ![idxA, idxB, idxC, idxC, idxB, idxA]
    (by intro i; revert i; decide) (by decide) (by decide) (by decide)

/-- Post-move 6-crossing `c`-even diagram obtained from `deltaBeforeWitness` by a $\Delta$-move. -/
def deltaAfterWitness : IndexedGaussCode 6 :=
  mkDiagram 6 ![1, 0, 2, 1, 0, 2, 3, 3, 4, 5, 4, 5]
    ![true, false, true, false, true, false, false, true, false, false, true, true]
    (fun _ => 1) ![3, 4, 5, 0, 1, 2, 7, 6, 10, 11, 8, 9]
    ![idxA, idxB, idxC, idxC, idxB, idxA]
    (by intro i; revert i; decide) (by decide) (by decide) (by decide)

private theorem deltaBeforeWitness_partner (i : Fin 12) :
    deltaBeforeWitness.code.partner.val i =
      (![5, 2, 1, 4, 3, 0, 7, 6, 10, 11, 8, 9] : Fin 12 → Fin 12) i := by
  dsimp only [deltaBeforeWitness, mkDiagram]
  exact PerfectMatching.ofInvolutive_apply _ _ i

private theorem deltaAfterWitness_partner (i : Fin 12) :
    deltaAfterWitness.code.partner.val i =
      (![3, 4, 5, 0, 1, 2, 7, 6, 10, 11, 8, 9] : Fin 12 → Fin 12) i := by
  dsimp only [deltaAfterWitness, mkDiagram]
  exact PerfectMatching.ofInvolutive_apply _ _ i

/-- `deltaBeforeWitness` is `c`-even. -/
theorem deltaBeforeWitness_isCEven : deltaBeforeWitness.IsCEven := by
  rw [IndexedGaussCode.isCEven_def, IndexedGaussCode.isParityEven_def,
    IndexedGaussCode.parityCount_eq_sum]
  decide

/-- `deltaAfterWitness` is `c`-even. -/
theorem deltaAfterWitness_isCEven : deltaAfterWitness.IsCEven := by
  rw [IndexedGaussCode.isCEven_def, IndexedGaussCode.isParityEven_def,
    IndexedGaussCode.parityCount_eq_sum]
  decide

/-- `deltaBeforeWitness` and `deltaAfterWitness` are related by `IsDeltaMoveStep`. -/
theorem isDeltaMoveStep_deltaWitness :
    IsDeltaMoveStep deltaBeforeWitness deltaAfterWitness := by
  refine ⟨0, 1, 2, 0, 1, 4, 5, 2, 3,
    by decide, by decide, by decide, rfl, rfl, rfl,
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    Or.inl ⟨rfl, rfl⟩, by decide,
    Or.inr ⟨rfl, rfl⟩, by decide,
    Or.inl ⟨rfl, rfl⟩, by decide,
    by decide, rfl, rfl, ?_, ?_⟩
  · funext i
    dsimp [deltaBeforeWitness, deltaAfterWitness, mkDiagram]
    fin_cases i <;> decide
  · funext i
    dsimp [deltaBeforeWitness, deltaAfterWitness, mkDiagram]
    fin_cases i <;> decide

/-- The image of `wordBefore deltaBeforeWitness` in `DihedralGroup 4 × DihedralGroup 4` is
`(r 2, r 2)`. -/
theorem deltaBeforeWitness_wordBefore_mulEquiv :
    mulEquivDihedralProd (wordBefore deltaBeforeWitness) =
      (DihedralGroup.r 2, DihedralGroup.r 2) := by
  rw [wordBefore_eq_wordWith, mulEquivDihedralProd_wordWith true deltaBeforeWitness
    ![0, 1, 1, 2, 2, 0, 3, 3, 4, 5, 4, 5]
    ![false, true, false, true, false, true, false, true, false, false, true, true]
    ![5, 2, 1, 4, 3, 0, 7, 6, 10, 11, 8, 9] ![idxA, idxB, idxC, idxC, idxB, idxA]
    (fun _ => rfl) (fun _ => rfl) deltaBeforeWitness_partner (fun _ => rfl)]
  decide

/-- `wordBefore deltaAfterWitness` equals `1 : GroupD`. -/
theorem deltaAfterWitness_wordBefore_eq_one : wordBefore deltaAfterWitness = 1 := by
  apply mulEquivDihedralProd.injective
  rw [map_one, wordBefore_eq_wordWith, mulEquivDihedralProd_wordWith true deltaAfterWitness
    ![1, 0, 2, 1, 0, 2, 3, 3, 4, 5, 4, 5]
    ![true, false, true, false, true, false, false, true, false, false, true, true]
    ![3, 4, 5, 0, 1, 2, 7, 6, 10, 11, 8, 9] ![idxA, idxB, idxC, idxC, idxB, idxA]
    (fun _ => rfl) (fun _ => rfl) deltaAfterWitness_partner (fun _ => rfl)]
  decide

/-- `wordBefore deltaBeforeWitness` and `wordBefore deltaAfterWitness` are not
`CompactWordEquiv`. -/
theorem not_compactWordEquiv_deltaWitness :
    ¬ CompactWordEquiv (wordBefore deltaBeforeWitness) (wordBefore deltaAfterWitness) := by
  intro h
  rw [deltaAfterWitness_wordBefore_eq_one, compactWordEquiv_iff_isConj, isConj_one_left] at h
  have h' := congrArg mulEquivDihedralProd h
  rw [deltaBeforeWitness_wordBefore_mulEquiv, map_one] at h'
  exact absurd h' (by decide)

/-- The $\Delta$-move between `deltaBeforeWitness` and `deltaAfterWitness` is not an `IsR3Step`.
-/
theorem not_isR3Step_deltaWitness : ¬ IsR3Step deltaBeforeWitness deltaAfterWitness := by
  intro h
  have heq := wordBefore_eq_of_isR3Step h
  rw [deltaAfterWitness_wordBefore_eq_one] at heq
  have h' := congrArg mulEquivDihedralProd heq
  rw [deltaBeforeWitness_wordBefore_mulEquiv, map_one] at h'
  exact absurd h' (by decide)

/-- `deltaBeforeWitness` and `deltaAfterWitness` are not equivalent as long virtual knots. -/
theorem not_longIndexedEquiv_deltaWitness :
    ¬ LongIndexedEquiv ⟨6, deltaBeforeWitness⟩ ⟨6, deltaAfterWitness⟩ := by
  intro h
  have heq := wordBefore_eq_of_longIndexedEquiv h
  exact not_compactWordEquiv_deltaWitness (heq ▸ compactWordEquiv_refl _)

/-- `deltaBeforeWitness` and `deltaAfterWitness` are not equivalent as compact virtual knots. -/
theorem not_compactIndexedEquiv_deltaWitness :
    ¬ CompactIndexedEquiv ⟨6, deltaBeforeWitness.forgetBasepoint⟩
        ⟨6, deltaAfterWitness.forgetBasepoint⟩ := by
  intro h
  exact not_compactWordEquiv_deltaWitness
    (compactWordEquiv_of_compactIndexedEquiv_forgetBasepoint h deltaBeforeWitness_isCEven)

/-! ### `c`-odd sharpness counterexamples -/

/-- A 3-crossing `c`-odd diagram whose `wordBefore` changes conjugacy class under basepoint
rotation. -/
def coddRotationWitness : IndexedGaussCode 3 :=
  mkDiagram 3 ![0, 1, 2, 0, 1, 2] ![false, false, false, true, true, true]
    (fun _ => 1) ![3, 4, 5, 0, 1, 2] ![idxA, idxA, idxC]
    (by intro i; revert i; decide) (by decide) (by decide) (by decide)

private theorem coddRotationWitness_partner (i : Fin 6) :
    coddRotationWitness.code.partner.val i = (![3, 4, 5, 0, 1, 2] : Fin 6 → Fin 6) i := by
  dsimp only [coddRotationWitness, mkDiagram]
  exact PerfectMatching.ofInvolutive_apply _ _ i

private theorem coddRotationWitness_rotateBasepoint_partner (i : Fin 6) :
    (IndexedGaussCode.rotateBasepoint 3 coddRotationWitness).code.partner.val i =
      (![3, 4, 5, 0, 1, 2] : Fin 6 → Fin 6) i := by
  rw [IndexedGaussCode.code_rotateBasepoint, BasedOrientedGaussCode.partner_rotateBasepoint,
    PerfectMatching.congr_val_apply, Equiv.symm_symm, coddRotationWitness_partner]
  fin_cases i <;> decide

/-- `coddRotationWitness` is `c`-odd. -/
theorem coddRotationWitness_isCOdd : coddRotationWitness.IsCOdd := by
  rw [IndexedGaussCode.isCOdd_iff_not_isCEven, IndexedGaussCode.isCEven_def,
    IndexedGaussCode.isParityEven_def, IndexedGaussCode.parityCount_eq_sum]
  decide

/-- `wordBefore coddRotationWitness` equals `1 : GroupD`. -/
theorem coddRotationWitness_wordBefore_eq_one : wordBefore coddRotationWitness = 1 := by
  apply mulEquivDihedralProd.injective
  rw [map_one, wordBefore_eq_wordWith, mulEquivDihedralProd_wordWith true coddRotationWitness
    ![0, 1, 2, 0, 1, 2] ![false, false, false, true, true, true]
    ![3, 4, 5, 0, 1, 2] ![idxA, idxA, idxC]
    (fun _ => rfl) (fun _ => rfl) coddRotationWitness_partner (fun _ => rfl)]
  decide

/-- Rotating the basepoint of `coddRotationWitness` once yields a word mapping to `(1, r 2)`. -/
theorem coddRotationWitness_rotateBasepoint_wordBefore :
    mulEquivDihedralProd (wordBefore (IndexedGaussCode.rotateBasepoint 3 coddRotationWitness)) =
      (1, DihedralGroup.r 2) := by
  rw [wordBefore_eq_wordWith, mulEquivDihedralProd_wordWith true
    (IndexedGaussCode.rotateBasepoint 3 coddRotationWitness)
    ![1, 2, 0, 1, 2, 0] ![false, false, true, true, true, false]
    ![3, 4, 5, 0, 1, 2] ![idxA, idxA, idxC]
    (fun i => by
      rw [IndexedGaussCode.code_rotateBasepoint, BasedOrientedGaussCode.visit_rotateBasepoint]
      dsimp only [coddRotationWitness, mkDiagram]
      fin_cases i <;> decide)
    (fun i => by
      rw [IndexedGaussCode.code_rotateBasepoint, BasedOrientedGaussCode.over_rotateBasepoint]
      dsimp only [coddRotationWitness, mkDiagram]
      fin_cases i <;> decide)
    coddRotationWitness_rotateBasepoint_partner (fun _ => rfl)]
  decide

/-- Basepoint rotation on the `c`-odd diagram `coddRotationWitness` does not preserve
`CompactWordEquiv`. -/
theorem not_compactWordEquiv_coddRotation :
    ¬ CompactWordEquiv (wordBefore coddRotationWitness)
        (wordBefore (IndexedGaussCode.rotateBasepoint 3 coddRotationWitness)) := by
  intro h
  rw [coddRotationWitness_wordBefore_eq_one, compactWordEquiv_iff_isConj, isConj_one_right] at h
  have h' := congrArg mulEquivDihedralProd h
  rw [map_one, coddRotationWitness_rotateBasepoint_wordBefore] at h'
  exact absurd h' (by decide)

/-- A 2-crossing `c`-odd diagram distinguishing `wordBefore` and `wordAfter`. -/
def coddTwinDiffWitness : IndexedGaussCode 2 :=
  mkDiagram 2 ![0, 1, 0, 1] ![false, false, true, true]
    (fun _ => 1) ![2, 3, 0, 1] ![idxA, idxC]
    (by intro i; revert i; decide) (by decide) (by decide) (by decide)

private theorem coddTwinDiffWitness_partner (i : Fin 4) :
    coddTwinDiffWitness.code.partner.val i = (![2, 3, 0, 1] : Fin 4 → Fin 4) i := by
  dsimp only [coddTwinDiffWitness, mkDiagram]
  exact PerfectMatching.ofInvolutive_apply _ _ i

/-- `coddTwinDiffWitness` is `c`-odd. -/
theorem coddTwinDiffWitness_isCOdd : coddTwinDiffWitness.IsCOdd := by
  rw [IndexedGaussCode.isCOdd_iff_not_isCEven, IndexedGaussCode.isCEven_def,
    IndexedGaussCode.isParityEven_def, IndexedGaussCode.parityCount_eq_sum]
  decide

/-- The image of `wordBefore coddTwinDiffWitness` in `DihedralGroup 4 × DihedralGroup 4` is
`(sr 2, sr 0)`. -/
theorem coddTwinDiffWitness_wordBefore_mulEquiv :
    mulEquivDihedralProd (wordBefore coddTwinDiffWitness) =
      (DihedralGroup.sr 2, DihedralGroup.sr 0) := by
  rw [wordBefore_eq_wordWith, mulEquivDihedralProd_wordWith true coddTwinDiffWitness
    ![0, 1, 0, 1] ![false, false, true, true] ![2, 3, 0, 1] ![idxA, idxC]
    (fun _ => rfl) (fun _ => rfl) coddTwinDiffWitness_partner (fun _ => rfl)]
  decide

/-- The image of `wordAfter coddTwinDiffWitness` in `DihedralGroup 4 × DihedralGroup 4` is
`(sr 0, sr 2)`. -/
theorem coddTwinDiffWitness_wordAfter_mulEquiv :
    mulEquivDihedralProd (wordAfter coddTwinDiffWitness) =
      (DihedralGroup.sr 0, DihedralGroup.sr 2) := by
  rw [wordAfter_eq_wordWith, mulEquivDihedralProd_wordWith false coddTwinDiffWitness
    ![0, 1, 0, 1] ![false, false, true, true] ![2, 3, 0, 1] ![idxA, idxC]
    (fun _ => rfl) (fun _ => rfl) coddTwinDiffWitness_partner (fun _ => rfl)]
  decide

/-- On the `c`-odd diagram `coddTwinDiffWitness`, `wordBefore` and `wordAfter` differ. -/
theorem coddTwinDiffWitness_wordBefore_ne_wordAfter :
    wordBefore coddTwinDiffWitness ≠ wordAfter coddTwinDiffWitness := by
  intro h
  have h' := congrArg mulEquivDihedralProd h
  rw [coddTwinDiffWitness_wordBefore_mulEquiv, coddTwinDiffWitness_wordAfter_mulEquiv] at h'
  exact absurd h' (by decide)

/-! ### Odd-parity non-triviality and joint R1/R2/R3 non-vacuity -/

/-- `r3WitnessBefore` is simultaneously `a`-odd, `b`-odd, and `c`-odd. -/
theorem r3WitnessBefore_isOdd_all :
    r3WitnessBefore.IsAOdd ∧ r3WitnessBefore.IsBOdd ∧ r3WitnessBefore.IsCOdd := by
  refine ⟨?_, ?_, ?_⟩
  · rw [IndexedGaussCode.isAOdd_iff_not_isAEven, IndexedGaussCode.isAEven_def,
      IndexedGaussCode.isParityEven_def, IndexedGaussCode.parityCount_eq_sum,
      r3WitnessBefore_parity]
    decide
  · rw [IndexedGaussCode.isBOdd_iff_not_isBEven, IndexedGaussCode.isBEven_def,
      IndexedGaussCode.isParityEven_def, IndexedGaussCode.parityCount_eq_sum,
      r3WitnessBefore_parity]
    decide
  · rw [IndexedGaussCode.isCOdd_iff_not_isCEven, IndexedGaussCode.isCEven_def,
      IndexedGaussCode.isParityEven_def, IndexedGaussCode.parityCount_eq_sum,
      r3WitnessBefore_parity]
    decide

/-- Because `r3WitnessBefore` has odd crossing parity, it is not long-Reidemeister equivalent to
the crossing-free unknot. -/
theorem r3WitnessBefore_not_long_empty :
    ¬ LongIndexedEquiv ⟨3, r3WitnessBefore⟩ ⟨0, IndexedGaussCode.empty⟩ := by
  refine not_longIndexedEquiv_empty_of_isParityOdd idxC_ne_zero ?_
  rw [IndexedGaussCode.isParityOdd_iff_not_isParityEven, ← IndexedGaussCode.isCEven_def,
    ← IndexedGaussCode.isCOdd_iff_not_isCEven]
  exact r3WitnessBefore_isOdd_all.2.2

/-- Because `r3WitnessBefore` has odd crossing parity, it is not compact-Reidemeister equivalent
to the crossing-free unknot. -/
theorem r3WitnessBefore_not_compact_empty :
    ¬ CompactIndexedEquiv ⟨3, r3WitnessBefore.forgetBasepoint⟩
        ⟨0, IndexedGaussCode.empty.forgetBasepoint⟩ := by
  refine not_compactIndexedEquiv_empty_of_isParityOdd idxC_ne_zero ?_
  rw [UnbasedIndexedGaussCode.isParityOdd_iff_not_isParityEven,
    UnbasedIndexedGaussCode.isParityEven_forgetBasepoint,
    ← IndexedGaussCode.isCEven_def, ← IndexedGaussCode.isCOdd_iff_not_isCEven]
  exact r3WitnessBefore_isOdd_all.2.2

/-- On the sign-coherent third Reidemeister pair `(r3WitnessBefore, r3WitnessAfter)`,
`wordBefore` maps to `(r 1, r 3)`, is invariant under the move, and is non-trivial in `GroupD`. -/
theorem r3Witness_nontrivial_wordBefore :
    mulEquivDihedralProd (wordBefore r3WitnessBefore) =
      (DihedralGroup.r 1, DihedralGroup.r 3) ∧
    wordBefore r3WitnessBefore = wordBefore r3WitnessAfter ∧
    wordBefore r3WitnessBefore ≠ 1 := by
  have hwb : mulEquivDihedralProd (wordBefore r3WitnessBefore) =
      (DihedralGroup.r 1, DihedralGroup.r 3) := by
    rw [wordBefore_eq_wordWith, mulEquivDihedralProd_wordWith true r3WitnessBefore
      ![0, 1, 0, 2, 1, 2] ![true, true, false, true, false, false]
      ![2, 4, 0, 5, 1, 3] ![idxA, idxB, idxC]
      (fun i => by rw [r3WitnessBefore_visit])
      (fun i => by rw [r3WitnessBefore_over])
      r3WitnessBefore_partner
      (fun c => by rw [r3WitnessBefore_parity])]
    decide
  refine ⟨hwb, (wordBefore_eq_of_isR3Step isR3Step_r3Witness.1).symm, fun h => ?_⟩
  have h' := congrArg mulEquivDihedralProd h
  rw [hwb, map_one] at h'
  exact absurd h' (by decide)

/-- `remark3Witness` admits concrete R1 and R2 moves preserving both `c`-evenness and
non-triviality of `w(D)`. -/
theorem remark3Witness_r1_r2_nontrivial :
    IsR1Step remark3Witness (remark3Witness.insertKink 0 true 1) ∧
    (remark3Witness.insertKink 0 true 1).IsCEven ∧
    wordBefore (remark3Witness.insertKink 0 true 1) ≠ 1 ∧
    IsR2Step remark3Witness (remark3Witness.insertR2End idxC true 1) ∧
    (remark3Witness.insertR2End idxC true 1).IsCEven ∧
    wordBefore (remark3Witness.insertR2End idxC true 1) ≠ 1 := by
  have hr1 : IsR1Step remark3Witness (remark3Witness.insertKink 0 true 1) := ⟨0, true, 1, rfl⟩
  have hr2 : IsR2Step remark3Witness (remark3Witness.insertR2End idxC true 1) :=
    isR2Step_insertR2End remark3Witness idxC true 1
  refine ⟨hr1, ?_, ?_, hr2, ?_, ?_⟩
  · rw [IndexedGaussCode.isCEven_def, IndexedGaussCode.isParityEven_def,
      parityCount_eq_of_isR1Step hr1 idxC_ne_zero]
    exact remark3Witness_isCEven
  · rw [wordBefore_eq_of_isR1Step hr1]
    exact remark3Witness_wordBefore_ne_one
  · rw [IndexedGaussCode.isCEven_def, IndexedGaussCode.isParityEven_def]
    exact (even_parityCount_iff_of_isR2Step hr2 idxC).mp remark3Witness_isCEven
  · rw [wordBefore_eq_of_isR2Step hr2]
    exact remark3Witness_wordBefore_ne_one

end Papers.arxiv_2201_00209
