module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias S. Kotsireas and Arne Winterhof,
   "Quaternary Legendre Pairs", arXiv:2212.10953 (dated 2022-12-21),
   https://arxiv.org/abs/2212.10953. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10953.Hadamard
public import Papers.arxiv_2212_10953.ListChecker
public import Papers.arxiv_2212_10953.SeedDecompression

/-!
# Explicit Quaternary Legendre Pair Witnesses from Prime Seeds

Formalization of the generic list-based $2$-decompression builders for the prime-length seed pairs
$(A_p, B_p)$ and the seven explicit quaternary Legendre pair witnesses of length $2p$ for
$p \in \{3, 5, 7, 13, 19, 31, 41\}$ from Section 3 of Ilias S. Kotsireas and Arne Winterhof,
*Quaternary Legendre Pairs* (`arXiv:2212.10953`), together with the resulting quaternary Hadamard
matrices of order $4p + 2$, binary Hadamard matrices of order $8p + 4$, and a concrete witness
for the `DFT(B, p)` alternating-sign discrepancy at half-length frequency.

## Main declarations

1. **Generic decompression builders and bridge theorems (`Papers.arxiv_2212_10953`)**:
   - `decompressedAList`, `decompressedAList_def`, `length_decompressedAList`,
     `checkQuatSeqList_decompressedAList`, `ofListSeq_decompressedAList`.
   - `decompressedBList`, `decompressedBList_def`, `length_decompressedBList`,
     `checkQuatSeqList_decompressedBList`, `seedTableB`, `seedTableB_def`, `seedTableB_zero`,
     `seedTableB_half`, `isQuaternarySeq_seedTableB`, `compressTwo_seedTableB`,
     `isAntisymmetricDecompB_seedTableB`, `isLegendrePair_decompressedA_seedTableB`,
     `sum_decompressedA_one`, `sum_seedTableB`,
     `isQuaternaryHadamard_evenLegendreHadamard_seedTable`,
     `exists_isQuaternaryHadamard_seedTable`, `exists_isBinaryHadamard_seedTable`.
2. **Prime table constructions (`p = 3, 5, 7, 13, 19, 31, 41`, `Papers.arxiv_2212_10953`)**:
   - `seedHalf3`, `seedWitnessB3`, `checkQuatLPList_seedWitness_3`,
     `isQuaternarySeq_seedWitnessB3`, `isLegendrePair_seedWitness_3`,
     `compressTwo_seedWitnessB3`, `isAntisymmetricDecompB_seedWitnessB3`,
     `isQuaternaryHadamard_seedWitness_3`, `exists_isBinaryHadamard_seedWitness_3`,
     and the corresponding declarations for `p = 5, 7, 13, 19, 31, 41`.
3. **Half-length DFT proof-step discrepancy witness (`Papers.arxiv_2212_10953`)**:
   - `dftPos_seedWitnessB3_half`, `psd_seedWitnessB3_half`,
     `sum_diff_seedWitnessB3_eq`, `dftPos_seedWitnessB3_half_ne_sum_diff`.

## Source correspondence

- `main.tex` (`arXiv:2212.10953`, Section 3):
  - Lines 324–325: `dftPos_seedWitnessB3_half`, `sum_diff_seedWitnessB3_eq`,
    `dftPos_seedWitnessB3_half_ne_sum_diff`.
  - Lines 362–378: `decompressedAList`, `ofListSeq_decompressedAList`
    (holding for every prime `p`, dropping the redundant `p ≠ 2` hypothesis),
    `decompressedBList`, `seedTableB`, and the seven prime witnesses `seedWitnessB3`,
    `seedWitnessB5`, `seedWitnessB7`, `seedWitnessB13`, `seedWitnessB19`, `seedWitnessB31`,
    `seedWitnessB41`.

## Formalization notes

- `main.tex` (`arXiv:2212.10953`), lines 324–325: in the proof of
  the half-length DFT identity (`\label{Thm2}`, part 5), the alternating factor `(-1)^j` is omitted
  from the intermediate sum for `DFT(B, p)`. On the `p = 3` table sequence `seedWitnessB3`,
  `DFT(B, 3) = -3 - i` (with `(-3)^2 + (-1)^2 = 10 = 4 * 3 - 2` and `Odd (-3) ∧ Odd (-1)`),
  whereas the unalternated sum `∑_{j=0}^{2} (b_j - b_{j+3})` equals `1 - i ≠ -3 - i`.
-/

public section

namespace Papers.arxiv_2212_10953

open ZMod Matrix
open scoped BigOperators

/-! ### 1. Generic Decompression Builders and Bridge Theorems -/

section GenericBuilders

private def pairToComplex (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private lemma pairToComplex_neg (p : ℤ × ℤ) :
    pairToComplex (-p.1, -p.2) = -pairToComplex p := by
  simp only [pairToComplex]
  push_cast
  ring

private lemma isQuatPair_neg {p : ℤ × ℤ} (h : isQuatPair p = true) :
    isQuatPair (-p.1, -p.2) = true := by
  have hc : ((p == (1, 0)) || (p == (-1, 0)) || (p == (0, 1)) || (p == (0, -1))) = true := h
  simp only [Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with ((rfl | rfl) | rfl) | rfl <;> rfl

private def quadResSquares (p : ℕ) : List ℕ :=
  (List.range (p - 1)).map fun k ↦ ((k + 1) * (k + 1)) % p

private lemma mem_quadResSquares_iff {p r : ℕ} :
    r ∈ quadResSquares p ↔ ∃ k < p - 1, ((k + 1) * (k + 1)) % p = r := by
  simp [quadResSquares, List.mem_map, List.mem_range]

private lemma quadResSquares_elem_iff_isSquare {p r : ℕ} [Fact p.Prime]
    (hr1 : 1 ≤ r) (hrp : r < p) :
    (quadResSquares p).elem r = true ↔ IsSquare (r : ZMod p) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rw [List.elem_iff, mem_quadResSquares_iff]
  constructor
  · rintro ⟨k, _, hk⟩
    refine ⟨((k + 1 : ℕ) : ZMod p), ?_⟩
    have hmod : (((k + 1) * (k + 1) : ℕ) : ZMod p) = (r : ZMod p) := by
      rw [← natCast_mod, hk]
    simpa [Nat.cast_mul] using hmod.symm
  · rintro ⟨y, hy⟩
    have hr_ne : (r : ZMod p) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [val_natCast_of_lt hrp, val_zero] at hv
      omega
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hy
      exact hr_ne hy
    have hy_pos : 0 < y.val := Nat.pos_of_ne_zero fun h ↦ hy0 ((val_eq_zero y).mp h)
    have hy_lt : y.val < p := y.val_lt
    refine ⟨y.val - 1, by omega, ?_⟩
    rw [show y.val - 1 + 1 = y.val by omega]
    have hz : (((y.val * y.val : ℕ) % p : ℕ) : ZMod p) = (r : ZMod p) := by
      rw [natCast_mod, Nat.cast_mul, natCast_zmod_val, ← hy]
    have hv := congrArg ZMod.val hz
    rwa [val_natCast_of_lt (Nat.mod_lt _ hp_pos), val_natCast_of_lt hrp] at hv

private def decompressedAMidList (p : ℕ) : List (ℤ × ℤ) :=
  let sqs := quadResSquares p
  (List.range (p - 1)).map fun k ↦ if sqs.elem (k + 1) then (1, 0) else (-1, 0)

private lemma length_decompressedAMidList (p : ℕ) :
    (decompressedAMidList p).length = p - 1 := by
  simp [decompressedAMidList]

private lemma getElem?_decompressedAMidList {p i : ℕ} (hi : i < p - 1) :
    (decompressedAMidList p)[i]? =
      some (if (quadResSquares p).elem (i + 1) then (1, 0) else (-1, 0)) := by
  simp [decompressedAMidList, hi]

/-- Computable Gaussian-integer pair list `(a_0, ..., a_{2p-1})` of length `2 * p` representing
the canonical $2$-decompression of `seedA p` with `a_0 = 1`, `a_p = -1`, and
`a_j = a_{j+p} = (j / p)` for `1 ≤ j ≤ p - 1`. -/
@[expose] def decompressedAList (p : ℕ) : List (ℤ × ℤ) :=
  if p = 0 then [] else
    let sqs := (List.range (p - 1)).map fun k ↦ ((k + 1) * (k + 1)) % p
    let mid := (List.range (p - 1)).map fun k ↦ if sqs.elem (k + 1) then (1, 0) else (-1, 0)
    [(1, 0)] ++ mid ++ [(-1, 0)] ++ mid

/-- Definitional unfolding of `decompressedAList`. -/
theorem decompressedAList_def (p : ℕ) :
    decompressedAList p = if p = 0 then [] else
      let sqs := (List.range (p - 1)).map fun k ↦ ((k + 1) * (k + 1)) % p
      let mid := (List.range (p - 1)).map fun k ↦ if sqs.elem (k + 1) then (1, 0) else (-1, 0)
      [(1, 0)] ++ mid ++ [(-1, 0)] ++ mid := rfl

private lemma decompressedAList_eq_of_ne_zero {p : ℕ} (hp : p ≠ 0) :
    decompressedAList p =
      [(1, 0)] ++ decompressedAMidList p ++ [(-1, 0)] ++ decompressedAMidList p := by
  simp [decompressedAList_def, hp, decompressedAMidList, quadResSquares]

/-- Length of `decompressedAList p` equals `2 * p`. -/
theorem length_decompressedAList (p : ℕ) : (decompressedAList p).length = 2 * p := by
  by_cases hp : p = 0
  · subst hp; simp [decompressedAList_def]
  · rw [decompressedAList_eq_of_ne_zero hp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_decompressedAMidList]
    omega

/-- `decompressedAList p` is accepted by `checkQuatSeqList (2 * p)` for all `p : ℕ`. -/
theorem checkQuatSeqList_decompressedAList (p : ℕ) :
    checkQuatSeqList (2 * p) (decompressedAList p) = true := by
  rw [checkQuatSeqList_def, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨length_decompressedAList p, ?_⟩
  by_cases hp : p = 0
  · subst hp; simp [decompressedAList_def]
  · rw [decompressedAList_eq_of_ne_zero hp]
    intro x hx
    simp only [decompressedAMidList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hx
    rcases hx with ((rfl | ⟨k, _, rfl⟩) | rfl) | ⟨k, _, rfl⟩
    · decide
    · split_ifs <;> decide
    · decide
    · split_ifs <;> decide

private lemma getElem?_decompressedAList_zero {p : ℕ} (hp : p ≠ 0) :
    (decompressedAList p)[0]? = some (1, 0) := by
  rw [decompressedAList_eq_of_ne_zero hp]
  rfl

private lemma getElem?_decompressedAList_half {p : ℕ} (hp : p ≠ 0) :
    (decompressedAList p)[p]? = some (-1, 0) := by
  rw [decompressedAList_eq_of_ne_zero hp]
  rw [List.getElem?_append_left (by simp [length_decompressedAMidList]; omega)]
  rw [List.getElem?_append_right (by simp [length_decompressedAMidList]; omega)]
  have hsub : p - ([(1, 0)] ++ decompressedAMidList p).length = 0 := by
    simp [length_decompressedAMidList]; omega
  rw [hsub]
  rfl

private lemma getElem?_decompressedAList_of_ne {p k : ℕ} (hk0 : k ≠ 0) (hkp : k ≠ p)
    (hk2p : k < 2 * p) :
    (decompressedAList p)[k]? =
      some (if (quadResSquares p).elem (k % p) then (1, 0) else (-1, 0)) := by
  have hp : p ≠ 0 := by omega
  rw [decompressedAList_eq_of_ne_zero hp]
  rcases lt_or_gt_of_ne hkp with hlt | hgt
  · have hmod : k % p = k := Nat.mod_eq_of_lt hlt
    rw [List.getElem?_append_left (by simp [length_decompressedAMidList]; omega)]
    rw [List.getElem?_append_left (by simp [length_decompressedAMidList]; omega)]
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons, List.length_nil]
    rw [getElem?_decompressedAMidList (by omega), hmod, show k - 1 + 1 = k by omega]
  · have hmod : k % p = k - p := by
      conv_lhs => rw [show k = (k - p) + p by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [List.getElem?_append_right (by simp [length_decompressedAMidList]; omega)]
    have hidx : k - ([(1, 0)] ++ decompressedAMidList p ++ [(-1, 0)]).length = k - p - 1 := by
      simp [length_decompressedAMidList]; omega
    rw [hidx, getElem?_decompressedAMidList (by omega), hmod, show k - p - 1 + 1 = k - p by omega]

/-- For every prime `p`, lifting `decompressedAList p` to `ZMod (2 * p) → ℂ` recovers
`decompressedA p 1` (this holds for `p = 2` as well as all odd primes). -/
theorem ofListSeq_decompressedAList (p : ℕ) [Fact p.Prime] :
    ofListSeq (2 * p) (decompressedAList p) = decompressedA p 1 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ne : p ≠ 0 := hp_pos.ne'
  funext j
  by_cases hj0 : j = 0
  · subst hj0
    rw [ofListSeq_zero, getElem?_decompressedAList_zero hp_ne, decompressedA_zero]
    simp
  · by_cases hjp : j = (p : ZMod (2 * p))
    · subst hjp
      rw [ofListSeq_natCast_of_lt (2 * p) (decompressedAList p) (by omega),
        getElem?_decompressedAList_half hp_ne, decompressedA_half]
      simp
    · have hj_lt : j.val < 2 * p := j.val_lt
      have hjv0 : j.val ≠ 0 := fun h ↦ hj0 ((val_eq_zero j).mp h)
      have hjvp : j.val ≠ p := fun h ↦ hjp (by rw [← natCast_zmod_val j, h])
      rw [ofListSeq_apply, getElem?_decompressedAList_of_ne hjv0 hjvp hj_lt,
        decompressedA_apply_of_ne 1 hj0 hjp]
      set r := j.val % p
      have hr1 : 1 ≤ r := by
        rcases lt_or_gt_of_ne hjvp with hlt | hgt
        · dsimp only [r]; rw [Nat.mod_eq_of_lt hlt]; omega
        · dsimp only [r]
          rw [show j.val = (j.val - p) + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
          omega
      have hrp : r < p := Nat.mod_lt _ hp_pos
      have hr_ne : ((r : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        have hv := congrArg ZMod.val h0
        rw [Int.cast_natCast, val_natCast_of_lt hrp, val_zero] at hv
        omega
      cases hsq : (quadResSquares p).elem r
      · have hnot : ¬ IsSquare ((r : ℤ) : ZMod p) := by
          intro his
          have ht : (quadResSquares p).elem r = true :=
            (quadResSquares_elem_iff_isSquare hr1 hrp).mpr (by simpa using his)
          rw [hsq] at ht
          exact Bool.false_ne_true ht
        have hleg : legendreSym p r = -1 := (legendreSym.eq_neg_one_iff p).mpr hnot
        simp [hleg]
      · have his : IsSquare ((r : ℤ) : ZMod p) := by
          simpa using (quadResSquares_elem_iff_isSquare hr1 hrp).mp hsq
        have hleg : legendreSym p r = 1 := (legendreSym.eq_one_iff p hr_ne).mpr his
        simp [hleg]

private def negPair (x : ℤ × ℤ) : ℤ × ℤ := (-x.1, -x.2)

/-- Computable Gaussian-integer pair list `(b_0, ..., b_{2p-1})` implementing the antisymmetric
$2$-decompression pattern `b_0 = 1, b_p = i, b_{j+p} = b_{p-j} = -b_j` from
`half = [b_1, ..., b_{(p-1)/2}]`. -/
@[expose] def decompressedBList (half : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  let neg : ℤ × ℤ → ℤ × ℤ := fun x ↦ (-x.1, -x.2)
  [(1, 0)] ++ half ++ (half.reverse.map neg) ++ [(0, 1)] ++ (half.map neg) ++ half.reverse

/-- Definitional unfolding of `decompressedBList`. -/
theorem decompressedBList_def (half : List (ℤ × ℤ)) :
    decompressedBList half =
      let neg : ℤ × ℤ → ℤ × ℤ := fun x ↦ (-x.1, -x.2)
      [(1, 0)] ++ half ++ (half.reverse.map neg) ++ [(0, 1)] ++
        (half.map neg) ++ half.reverse := rfl

private lemma decompressedBList_eq_negPair (half : List (ℤ × ℤ)) :
    decompressedBList half =
      [(1, 0)] ++ half ++ (half.reverse.map negPair) ++ [(0, 1)] ++
        (half.map negPair) ++ half.reverse := rfl

/-- Length of `decompressedBList half` equals `4 * half.length + 2`. -/
theorem length_decompressedBList (half : List (ℤ × ℤ)) :
    (decompressedBList half).length = 4 * half.length + 2 := by
  rw [decompressedBList_def]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_reverse]
  ring

/-- `decompressedBList half` is accepted by `checkQuatSeqList (4 * m + 2)` whenever
`half` is accepted by `checkQuatSeqList m`. -/
theorem checkQuatSeqList_decompressedBList {m : ℕ} {half : List (ℤ × ℤ)}
    (h : checkQuatSeqList m half = true) :
    checkQuatSeqList (4 * m + 2) (decompressedBList half) = true := by
  rw [checkQuatSeqList_def, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h ⊢
  obtain ⟨hlen, hall⟩ := h
  refine ⟨by rw [length_decompressedBList, hlen], fun x hx ↦ ?_⟩
  rw [decompressedBList_def] at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_reverse] at hx
  rcases hx with ((((rfl | hx) | ⟨y, hy, rfl⟩) | rfl) | ⟨y, hy, rfl⟩) | hx
  · decide
  · exact hall x hx
  · exact isQuatPair_neg (hall y hy)
  · decide
  · exact isQuatPair_neg (hall y hy)
  · exact hall x hx

/-- Periodic sequence `ZMod (2 * p) → ℂ` built from `half = [b_1, ..., b_{(p-1)/2}]` via
`decompressedBList`. -/
@[expose] def seedTableB (p : ℕ) (half : List (ℤ × ℤ)) : ZMod (2 * p) → ℂ :=
  ofListSeq (2 * p) (decompressedBList half)

/-- Definitional unfolding of `seedTableB`. -/
theorem seedTableB_def (p : ℕ) (half : List (ℤ × ℤ)) :
    seedTableB p half = ofListSeq (2 * p) (decompressedBList half) := rfl

/-- Evaluation of `seedTableB` at `0`: `seedTableB p half 0 = 1`. -/
@[simp, grind =]
theorem seedTableB_zero (p : ℕ) (half : List (ℤ × ℤ)) : seedTableB p half 0 = 1 := by
  rw [seedTableB_def, ofListSeq_zero, decompressedBList_def]
  simp

private lemma decompressedBList_getElem?_first (half : List (ℤ × ℤ)) {j : ℕ} (hj1 : 1 ≤ j)
    (hjm : j ≤ half.length) :
    (decompressedBList half)[j]? = some half[j - 1] := by
  rw [decompressedBList_def, List.getElem?_append_left (by simp; omega),
    List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
    List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_nil, zero_add]
  exact List.getElem?_eq_getElem (by omega)

private lemma decompressedBList_getElem?_second {p : ℕ} (hp : Odd p) {half : List (ℤ × ℤ)}
    (hlen : half.length = (p - 1) / 2) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ (p - 1) / 2) :
    (decompressedBList half)[p - j]? = some (-half[j - 1].1, -half[j - 1].2) := by
  obtain ⟨m, rfl⟩ := hp; have hm : half.length = m := by omega
  rw [decompressedBList_def, List.getElem?_append_left (by simp [hm]; omega),
    List.getElem?_append_left (by simp [hm]; omega),
    List.getElem?_append_left (by simp [hm]; omega),
    List.getElem?_append_right (by simp [hm]; omega)]
  have hsub : 2 * m + 1 - j - ([(1, 0)] ++ half).length = m - j := by simp [hm]; omega
  rw [hsub, List.getElem?_eq_getElem (by simp [hm]; omega)]; congr 1
  simp only [List.getElem_map, List.getElem_reverse]
  have hidx : half.length - 1 - (m - j) = j - 1 := by omega
  simp [hidx]

private lemma decompressedBList_getElem?_half {p : ℕ} (hp : Odd p) {half : List (ℤ × ℤ)}
    (hlen : half.length = (p - 1) / 2) :
    (decompressedBList half)[p]? = some (0, 1) := by
  obtain ⟨m, rfl⟩ := hp; have hm : half.length = m := by omega
  rw [decompressedBList_eq_negPair, List.getElem?_append_left (by simp [hm]; omega),
    List.getElem?_append_left (by simp [hm]; omega),
    List.getElem?_append_right (by simp [hm]; omega)]
  have hsub : 2 * m + 1 - ([(1, 0)] ++ half ++ half.reverse.map negPair).length = 0 := by
    simp [hm]; omega
  rw [hsub]; rfl

private lemma decompressedBList_getElem?_third {p : ℕ} (hp : Odd p) {half : List (ℤ × ℤ)}
    (hlen : half.length = (p - 1) / 2) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ (p - 1) / 2) :
    (decompressedBList half)[j + p]? = some (-half[j - 1].1, -half[j - 1].2) := by
  obtain ⟨m, rfl⟩ := hp; have hm : half.length = m := by omega
  rw [decompressedBList_eq_negPair, List.getElem?_append_left (by simp [hm]; omega),
    List.getElem?_append_right (by simp [hm]; omega)]
  have hsub : j + (2 * m + 1) -
      ([(1, 0)] ++ half ++ half.reverse.map negPair ++ [(0, 1)]).length = j - 1 := by
    simp [hm]; omega
  rw [hsub, List.getElem?_eq_getElem (by simp [hm]; omega)]; simp [negPair]

private lemma decompressedBList_getElem?_fourth {p : ℕ} (hp : Odd p) {half : List (ℤ × ℤ)}
    (hlen : half.length = (p - 1) / 2) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ (p - 1) / 2) :
    (decompressedBList half)[2 * p - j]? = some half[j - 1] := by
  obtain ⟨m, rfl⟩ := hp; have hm : half.length = m := by omega
  rw [decompressedBList_eq_negPair, List.getElem?_append_right (by simp [hm]; omega)]
  have hsub : 2 * (2 * m + 1) - j -
      ([(1, 0)] ++ half ++ half.reverse.map negPair ++ [(0, 1)] ++ half.map negPair).length =
        m - j := by simp [hm]; omega
  rw [hsub, List.getElem?_eq_getElem (by simp [hm]; omega)]; congr 1
  rw [List.getElem_reverse]; congr 1; omega

/-- Evaluation of `seedTableB` at `p`: `seedTableB p half p = i`. -/
theorem seedTableB_half (p : ℕ) (hp : Odd p) {half : List (ℤ × ℤ)}
    (hlen : half.length = (p - 1) / 2) :
    seedTableB p half (p : ZMod (2 * p)) = Complex.I := by
  have hp_pos : 0 < p := hp.pos
  rw [seedTableB_def, ofListSeq_natCast_of_lt (2 * p) (decompressedBList half) (by omega),
    decompressedBList_getElem?_half hp hlen]
  simp

private lemma seedTableB_sub_half_eq_neg (p : ℕ) (hp : Odd p) {half : List (ℤ × ℤ)}
    (hlen : half.length = (p - 1) / 2) {j : ℕ} (hj : j ∈ Finset.Icc 1 ((p - 1) / 2)) :
    seedTableB p half ((p - j : ℕ) : ZMod (2 * p)) = -seedTableB p half (j : ZMod (2 * p)) := by
  rw [Finset.mem_Icc] at hj
  have hp_pos : 0 < p := hp.pos
  have hj_lt : j < 2 * p := by omega
  have hpj_lt : p - j < 2 * p := by omega
  rw [seedTableB_def, ofListSeq_natCast_of_lt _ _ hpj_lt,
    ofListSeq_natCast_of_lt _ _ hj_lt,
    decompressedBList_getElem?_second hp hlen hj.1 hj.2,
    decompressedBList_getElem?_first half hj.1 (hlen ▸ hj.2)]
  exact pairToComplex_neg _

private lemma seedTableB_add_half_eq_neg (p : ℕ) (hp : Odd p) {half : List (ℤ × ℤ)}
    (hlen : half.length = (p - 1) / 2) {j : ℕ} (hj : j ∈ Finset.Icc 1 (p - 1)) :
    seedTableB p half ((j + p : ℕ) : ZMod (2 * p)) = -seedTableB p half (j : ZMod (2 * p)) := by
  rw [Finset.mem_Icc] at hj
  obtain ⟨m, rfl⟩ := hp
  have hm : half.length = m := by omega
  have hj_lt : j < 2 * (2 * m + 1) := by omega
  have hjp_lt : j + (2 * m + 1) < 2 * (2 * m + 1) := by omega
  by_cases hjm : j ≤ m
  · rw [seedTableB_def, ofListSeq_natCast_of_lt _ _ hjp_lt,
      ofListSeq_natCast_of_lt _ _ hj_lt,
      decompressedBList_getElem?_third ⟨m, rfl⟩ hlen hj.1 (by omega),
      decompressedBList_getElem?_first half hj.1 (hm ▸ hjm)]
    exact pairToComplex_neg _
  · set k := 2 * m + 1 - j
    have hk1 : 1 ≤ k := by omega
    have hjp_eq : j + (2 * m + 1) = 2 * (2 * m + 1) - k := by omega
    have hj_eq : j = 2 * m + 1 - k := by omega
    rw [seedTableB_def, ofListSeq_natCast_of_lt _ _ hjp_lt,
      ofListSeq_natCast_of_lt _ _ hj_lt, hjp_eq, hj_eq,
      decompressedBList_getElem?_fourth ⟨m, rfl⟩ hlen hk1 (by omega),
      decompressedBList_getElem?_second ⟨m, rfl⟩ hlen hk1 (by omega)]
    change pairToComplex half[k - 1] = -pairToComplex (-half[k - 1].1, -half[k - 1].2)
    rw [pairToComplex_neg, neg_neg]

/-- `seedTableB p half` is a quaternary sequence whenever `p` is odd and `half` passes
`checkQuatSeqList ((p - 1) / 2)`. -/
theorem isQuaternarySeq_seedTableB (p : ℕ) (hp : Odd p) {half : List (ℤ × ℤ)}
    (hhalf : checkQuatSeqList ((p - 1) / 2) half = true) :
    IsQuaternarySeq (seedTableB p half) := by
  have hp_pos : 0 < p := hp.pos
  have : NeZero (2 * p) := ⟨by omega⟩
  obtain ⟨m, rfl⟩ := hp
  have hlen : 4 * ((2 * m + 1 - 1) / 2) + 2 = 2 * (2 * m + 1) := by omega
  rw [seedTableB_def]
  exact isQuaternarySeq_ofListSeq_of_check
    (hlen ▸ checkQuatSeqList_decompressedBList hhalf)

/-- The $2$-compression of `seedTableB p half` is `seedB p` whenever `p` is odd and
`half.length = (p - 1) / 2`. -/
theorem compressTwo_seedTableB (p : ℕ) (hp : Odd p) {half : List (ℤ × ℤ)}
    (hlen : half.length = (p - 1) / 2) :
    compressTwo (seedTableB p half) = seedB p := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  funext j
  by_cases hj : j = 0
  · subst hj
    rw [compressTwo_zero, seedB_zero, seedTableB_zero, seedTableB_half p hp hlen]
  · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h ↦ hj ((val_eq_zero j).mp h)
    have hj_lt : j.val < p := j.val_lt
    rw [compressTwo_apply, seedB_apply_ne_zero hj,
      seedTableB_add_half_eq_neg p hp hlen (Finset.mem_Icc.mpr ⟨hj_pos, by omega⟩),
      add_neg_cancel]

/-- `seedTableB p half` satisfies `IsAntisymmetricDecompB p` whenever `p` is odd and
`half` passes `checkQuatSeqList ((p - 1) / 2)`. -/
theorem isAntisymmetricDecompB_seedTableB (p : ℕ) (hp : Odd p) {half : List (ℤ × ℤ)}
    (hhalf : checkQuatSeqList ((p - 1) / 2) half = true) :
    IsAntisymmetricDecompB p (seedTableB p half) := by
  have hlen := length_of_checkQuatSeqList hhalf
  rw [isAntisymmetricDecompB_iff]
  exact ⟨isQuaternarySeq_seedTableB p hp hhalf, compressTwo_seedTableB p hp hlen,
    fun j hj ↦ seedTableB_sub_half_eq_neg p hp hlen hj⟩

/-- Soundness bridge from `checkQuatLPList` to `IsLegendrePair` for
`(decompressedA p 1, seedTableB p half)`. -/
theorem isLegendrePair_decompressedA_seedTableB (p : ℕ) [Fact p.Prime] {half : List (ℤ × ℤ)}
    (hLP : checkQuatLPList (2 * p) (decompressedAList p) (decompressedBList half) = true) :
    IsLegendrePair (decompressedA p 1) (seedTableB p half) := by
  rw [← ofListSeq_decompressedAList p, seedTableB_def]
  exact isLegendrePair_ofListSeq_of_check hLP

/-- Entry sum of `decompressedA p 1` vanishes for every odd prime `p`. -/
theorem sum_decompressedA_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ j : ZMod (2 * p), decompressedA p 1 j = 0 := by
  rw [← dftPos_zero, show (0 : ZMod (2 * p)) = ((2 * 0 : ℕ) : ZMod (2 * p)) by simp,
    dftPos_decompressedA_two_mul_eq_seedA (compressTwo_decompressedA p 1) 0, Nat.cast_zero,
    dftPos_seedA hp2 0]
  simp

/-- Entry sum of `seedTableB p half` equals `1 + i` for every odd `p` and `half` of length
`(p - 1) / 2`. -/
theorem sum_seedTableB (p : ℕ) [NeZero p] (hp : Odd p) {half : List (ℤ × ℤ)}
    (hlen : half.length = (p - 1) / 2) :
    ∑ j : ZMod (2 * p), seedTableB p half j = 1 + Complex.I := by
  rw [← dftPos_zero, show (0 : ZMod (2 * p)) = ((2 * 0 : ℕ) : ZMod (2 * p)) by simp,
    dftPos_decompressedB_two_mul (compressTwo_seedTableB p hp hlen) 0]

private lemma odd_of_checkQuatLPList_decompressedBList {p : ℕ} {half : List (ℤ × ℤ)}
    (hLP : checkQuatLPList (2 * p) (decompressedAList p) (decompressedBList half) = true) :
    Odd p ∧ p ≠ 2 ∧ half.length = (p - 1) / 2 := by
  have hlen := length_right_of_checkQuatLPList hLP
  rw [length_decompressedBList] at hlen
  exact ⟨⟨half.length, by omega⟩, by omega, by omega⟩

/-- Generic Hadamard bridge: any `half` accepted by `checkQuatLPList` yields a quaternary
Hadamard matrix `evenLegendreHadamard (decompressedA p 1) (seedTableB p half)` of order
`4 * p + 2`. -/
theorem isQuaternaryHadamard_evenLegendreHadamard_seedTable (p : ℕ) [Fact p.Prime]
    {half : List (ℤ × ℤ)}
    (hLP : checkQuatLPList (2 * p) (decompressedAList p) (decompressedBList half) = true) :
    IsQuaternaryHadamard
      (evenLegendreHadamard (decompressedA p 1) (seedTableB p half)) := by
  obtain ⟨hp_odd, hp2, hlen⟩ := odd_of_checkQuatLPList_decompressedBList hLP
  exact isQuaternaryHadamard_evenLegendreHadamard
    (isQuaternarySeq_decompressedA (p := p) (Or.inr (Or.inl rfl)))
    (by rw [seedTableB_def]; exact isQuaternarySeq_right_of_checkQuatLPList hLP)
    (isLegendrePair_decompressedA_seedTableB p hLP)
    (sum_decompressedA_one p hp2) (sum_seedTableB p hp_odd hlen)

/-- Generic existence of a quaternary Hadamard matrix of order `4 * p + 2` from a certified
`checkQuatLPList` witness. -/
theorem exists_isQuaternaryHadamard_seedTable (p : ℕ) [Fact p.Prime] {half : List (ℤ × ℤ)}
    (hLP : checkQuatLPList (2 * p) (decompressedAList p) (decompressedBList half) = true) :
    ∃ H : Matrix (Fin (4 * p + 2)) (Fin (4 * p + 2)) ℂ, IsQuaternaryHadamard H := by
  have heq : 2 * (2 * p) + 2 = 4 * p + 2 := by ring
  exact ⟨Matrix.reindex (finCongr heq) (finCongr heq)
      (evenLegendreHadamard (decompressedA p 1) (seedTableB p half)),
    (isQuaternaryHadamard_evenLegendreHadamard_seedTable p hLP).reindex
      (finCongr heq) (finCongr heq)⟩

/-- Generic existence of a binary Hadamard matrix of order `8 * p + 4` from a certified
`checkQuatLPList` witness via Cohn's doubling construction. -/
theorem exists_isBinaryHadamard_seedTable (p : ℕ) [Fact p.Prime] {half : List (ℤ × ℤ)}
    (hLP : checkQuatLPList (2 * p) (decompressedAList p) (decompressedBList half) = true) :
    ∃ H : Matrix (Fin (8 * p + 4)) (Fin (8 * p + 4)) ℝ, IsBinaryHadamard H := by
  have hB : IsQuaternarySeq (seedTableB p half) := by
    rw [seedTableB_def]; exact isQuaternarySeq_right_of_checkQuatLPList hLP
  obtain ⟨H, hH⟩ := exists_isBinaryHadamard_of_isLegendrePair
    (isQuaternarySeq_decompressedA (p := p) (Or.inr (Or.inl rfl))) hB
    (isLegendrePair_decompressedA_seedTableB p hLP)
  have heq : 4 * (2 * p) + 4 = 8 * p + 4 := by ring
  exact ⟨Matrix.reindex (finCongr heq) (finCongr heq) H, hH.reindex (finCongr heq) (finCongr heq)⟩

end GenericBuilders

/-! ### 2. All Seven Prime Seed Constructions (`p = 3, 5, 7, 13, 19, 31, 41`) -/

section PrimeWitnesses

/-! #### Prime `p = 3` (`ℓ = 6`) -/

/-- Half-sequence `[1]` for the `p = 3` antisymmetric $2$-decompression construction. -/
@[expose] def seedHalf3 : List (ℤ × ℤ) := [(1, 0)]

/-- Definitional unfolding of `seedHalf3`. -/
theorem seedHalf3_def : seedHalf3 = [(1, 0)] := rfl

/-- Decompressed witness sequence `B` of length `6` for `p = 3`. -/
@[expose] def seedWitnessB3 : ZMod 6 → ℂ := seedTableB 3 seedHalf3

/-- Definitional unfolding of `seedWitnessB3`. -/
theorem seedWitnessB3_def : seedWitnessB3 = seedTableB 3 seedHalf3 := rfl

/-- Kernel-checked `rfl` certificate for `(decompressedA 3 1, seedWitnessB3)`. -/
theorem checkQuatLPList_seedWitness_3 :
    checkQuatLPList 6 (decompressedAList 3) (decompressedBList seedHalf3) = true := by rfl

/-- `seedWitnessB3` is a quaternary sequence. -/
theorem isQuaternarySeq_seedWitnessB3 : IsQuaternarySeq seedWitnessB3 :=
  isQuaternarySeq_seedTableB 3 (by decide) (by rfl)

/-- `(decompressedA 3 1, seedWitnessB3)` is a quaternary Legendre pair of length `6`. -/
theorem isLegendrePair_seedWitness_3 :
    IsLegendrePair (decompressedA 3 1) seedWitnessB3 :=
  isLegendrePair_decompressedA_seedTableB 3 checkQuatLPList_seedWitness_3

/-- The $2$-compression of `seedWitnessB3` is `seedB 3`. -/
theorem compressTwo_seedWitnessB3 : compressTwo seedWitnessB3 = seedB 3 :=
  compressTwo_seedTableB 3 (by decide) (by rfl)

/-- `seedWitnessB3` satisfies `IsAntisymmetricDecompB 3`. -/
theorem isAntisymmetricDecompB_seedWitnessB3 : IsAntisymmetricDecompB 3 seedWitnessB3 :=
  isAntisymmetricDecompB_seedTableB 3 (by decide) (by rfl)

/-- Applying `evenLegendreHadamard` at `p = 3` yields a quaternary Hadamard matrix of order
`14`. -/
theorem isQuaternaryHadamard_seedWitness_3 :
    IsQuaternaryHadamard
      (evenLegendreHadamard (decompressedA 3 1) seedWitnessB3) :=
  isQuaternaryHadamard_evenLegendreHadamard_seedTable 3 checkQuatLPList_seedWitness_3

/-- Existence of a binary Hadamard matrix of order `28` from the `p = 3` seed witness. -/
theorem exists_isBinaryHadamard_seedWitness_3 :
    ∃ H : Matrix (Fin 28) (Fin 28) ℝ, IsBinaryHadamard H :=
  exists_isBinaryHadamard_seedTable 3 checkQuatLPList_seedWitness_3

/-! #### Prime `p = 5` (`ℓ = 10`) -/

/-- Half-sequence `[1, i]` for the `p = 5` antisymmetric $2$-decompression construction. -/
@[expose] def seedHalf5 : List (ℤ × ℤ) := [(1, 0), (0, 1)]

/-- Definitional unfolding of `seedHalf5`. -/
theorem seedHalf5_def : seedHalf5 = [(1, 0), (0, 1)] := rfl

/-- Decompressed witness sequence `B` of length `10` for `p = 5`. -/
@[expose] def seedWitnessB5 : ZMod 10 → ℂ := seedTableB 5 seedHalf5

/-- Definitional unfolding of `seedWitnessB5`. -/
theorem seedWitnessB5_def : seedWitnessB5 = seedTableB 5 seedHalf5 := rfl

/-- Kernel-checked `rfl` certificate for `(decompressedA 5 1, seedWitnessB5)`. -/
theorem checkQuatLPList_seedWitness_5 :
    checkQuatLPList 10 (decompressedAList 5) (decompressedBList seedHalf5) = true := by rfl

/-- `seedWitnessB5` is a quaternary sequence. -/
theorem isQuaternarySeq_seedWitnessB5 : IsQuaternarySeq seedWitnessB5 :=
  isQuaternarySeq_seedTableB 5 (by decide) (by rfl)

/-- `(decompressedA 5 1, seedWitnessB5)` is a quaternary Legendre pair of length `10`. -/
theorem isLegendrePair_seedWitness_5 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    IsLegendrePair (decompressedA 5 1) seedWitnessB5 :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  isLegendrePair_decompressedA_seedTableB 5 checkQuatLPList_seedWitness_5

/-- The $2$-compression of `seedWitnessB5` is `seedB 5`. -/
theorem compressTwo_seedWitnessB5 : compressTwo seedWitnessB5 = seedB 5 :=
  compressTwo_seedTableB 5 (by decide) (by rfl)

/-- `seedWitnessB5` satisfies `IsAntisymmetricDecompB 5`. -/
theorem isAntisymmetricDecompB_seedWitnessB5 : IsAntisymmetricDecompB 5 seedWitnessB5 :=
  isAntisymmetricDecompB_seedTableB 5 (by decide) (by rfl)

/-- Applying `evenLegendreHadamard` at `p = 5` yields a quaternary Hadamard matrix of order
`22`. -/
theorem isQuaternaryHadamard_seedWitness_5 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    IsQuaternaryHadamard
      (evenLegendreHadamard (decompressedA 5 1) seedWitnessB5) :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  isQuaternaryHadamard_evenLegendreHadamard_seedTable 5 checkQuatLPList_seedWitness_5

/-- Existence of a binary Hadamard matrix of order `44` from the `p = 5` seed witness. -/
theorem exists_isBinaryHadamard_seedWitness_5 :
    ∃ H : Matrix (Fin 44) (Fin 44) ℝ, IsBinaryHadamard H :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exists_isBinaryHadamard_seedTable 5 checkQuatLPList_seedWitness_5

/-! #### Prime `p = 7` (`ℓ = 14`) -/

/-- Half-sequence `[1, -i, -1]` for the `p = 7` antisymmetric $2$-decompression construction. -/
@[expose] def seedHalf7 : List (ℤ × ℤ) := [(1, 0), (0, -1), (-1, 0)]

/-- Definitional unfolding of `seedHalf7`. -/
theorem seedHalf7_def : seedHalf7 = [(1, 0), (0, -1), (-1, 0)] := rfl

/-- Decompressed witness sequence `B` of length `14` for `p = 7`. -/
@[expose] def seedWitnessB7 : ZMod 14 → ℂ := seedTableB 7 seedHalf7

/-- Definitional unfolding of `seedWitnessB7`. -/
theorem seedWitnessB7_def : seedWitnessB7 = seedTableB 7 seedHalf7 := rfl

/-- Kernel-checked `rfl` certificate for `(decompressedA 7 1, seedWitnessB7)`. -/
theorem checkQuatLPList_seedWitness_7 :
    checkQuatLPList 14 (decompressedAList 7) (decompressedBList seedHalf7) = true := by rfl

/-- `seedWitnessB7` is a quaternary sequence. -/
theorem isQuaternarySeq_seedWitnessB7 : IsQuaternarySeq seedWitnessB7 :=
  isQuaternarySeq_seedTableB 7 (by decide) (by rfl)

/-- `(decompressedA 7 1, seedWitnessB7)` is a quaternary Legendre pair of length `14`. -/
theorem isLegendrePair_seedWitness_7 :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    IsLegendrePair (decompressedA 7 1) seedWitnessB7 :=
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  isLegendrePair_decompressedA_seedTableB 7 checkQuatLPList_seedWitness_7

/-- The $2$-compression of `seedWitnessB7` is `seedB 7`. -/
theorem compressTwo_seedWitnessB7 : compressTwo seedWitnessB7 = seedB 7 :=
  compressTwo_seedTableB 7 (by decide) (by rfl)

/-- `seedWitnessB7` satisfies `IsAntisymmetricDecompB 7`. -/
theorem isAntisymmetricDecompB_seedWitnessB7 : IsAntisymmetricDecompB 7 seedWitnessB7 :=
  isAntisymmetricDecompB_seedTableB 7 (by decide) (by rfl)

/-- Applying `evenLegendreHadamard` at `p = 7` yields a quaternary Hadamard matrix of order
`30`. -/
theorem isQuaternaryHadamard_seedWitness_7 :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    IsQuaternaryHadamard
      (evenLegendreHadamard (decompressedA 7 1) seedWitnessB7) :=
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  isQuaternaryHadamard_evenLegendreHadamard_seedTable 7 checkQuatLPList_seedWitness_7

/-- Existence of a binary Hadamard matrix of order `60` from the `p = 7` seed witness. -/
theorem exists_isBinaryHadamard_seedWitness_7 :
    ∃ H : Matrix (Fin 60) (Fin 60) ℝ, IsBinaryHadamard H :=
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exists_isBinaryHadamard_seedTable 7 checkQuatLPList_seedWitness_7

/-! #### Prime `p = 13` (`ℓ = 26`) -/

/-- Half-sequence `[1, 1, -1, i, 1, i]` for the `p = 13` antisymmetric $2$-decompression
construction. -/
@[expose] def seedHalf13 : List (ℤ × ℤ) :=
  [(1, 0), (1, 0), (-1, 0), (0, 1), (1, 0), (0, 1)]

/-- Definitional unfolding of `seedHalf13`. -/
theorem seedHalf13_def :
    seedHalf13 = [(1, 0), (1, 0), (-1, 0), (0, 1), (1, 0), (0, 1)] := rfl

/-- Decompressed witness sequence `B` of length `26` for `p = 13`. -/
@[expose] def seedWitnessB13 : ZMod 26 → ℂ := seedTableB 13 seedHalf13

/-- Definitional unfolding of `seedWitnessB13`. -/
theorem seedWitnessB13_def : seedWitnessB13 = seedTableB 13 seedHalf13 := rfl

/-- Kernel-checked `rfl` certificate for `(decompressedA 13 1, seedWitnessB13)`. -/
theorem checkQuatLPList_seedWitness_13 :
    checkQuatLPList 26 (decompressedAList 13) (decompressedBList seedHalf13) = true := by rfl

/-- `seedWitnessB13` is a quaternary sequence. -/
theorem isQuaternarySeq_seedWitnessB13 : IsQuaternarySeq seedWitnessB13 :=
  isQuaternarySeq_seedTableB 13 (by decide) (by rfl)

/-- `(decompressedA 13 1, seedWitnessB13)` is a quaternary Legendre pair of length `26`. -/
theorem isLegendrePair_seedWitness_13 :
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    IsLegendrePair (decompressedA 13 1) seedWitnessB13 :=
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  isLegendrePair_decompressedA_seedTableB 13 checkQuatLPList_seedWitness_13

/-- The $2$-compression of `seedWitnessB13` is `seedB 13`. -/
theorem compressTwo_seedWitnessB13 : compressTwo seedWitnessB13 = seedB 13 :=
  compressTwo_seedTableB 13 (by decide) (by rfl)

/-- `seedWitnessB13` satisfies `IsAntisymmetricDecompB 13`. -/
theorem isAntisymmetricDecompB_seedWitnessB13 : IsAntisymmetricDecompB 13 seedWitnessB13 :=
  isAntisymmetricDecompB_seedTableB 13 (by decide) (by rfl)

/-- Applying `evenLegendreHadamard` at `p = 13` yields a quaternary Hadamard matrix of
order `54`. -/
theorem isQuaternaryHadamard_seedWitness_13 :
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    IsQuaternaryHadamard
      (evenLegendreHadamard (decompressedA 13 1) seedWitnessB13) :=
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  isQuaternaryHadamard_evenLegendreHadamard_seedTable 13 checkQuatLPList_seedWitness_13

/-- Existence of a binary Hadamard matrix of order `108` from the `p = 13` seed witness. -/
theorem exists_isBinaryHadamard_seedWitness_13 :
    ∃ H : Matrix (Fin 108) (Fin 108) ℝ, IsBinaryHadamard H :=
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exists_isBinaryHadamard_seedTable 13 checkQuatLPList_seedWitness_13

/-! #### Prime `p = 19` (`ℓ = 38`) -/

/-- Half-sequence `[1, -1, 1, -i, -1, -i, -i, 1, 1]` for the `p = 19` antisymmetric
$2$-decompression construction. -/
@[expose] def seedHalf19 : List (ℤ × ℤ) :=
  [(1, 0), (-1, 0), (1, 0), (0, -1), (-1, 0), (0, -1), (0, -1), (1, 0), (1, 0)]

/-- Definitional unfolding of `seedHalf19`. -/
theorem seedHalf19_def :
    seedHalf19 =
      [(1, 0), (-1, 0), (1, 0), (0, -1), (-1, 0), (0, -1), (0, -1), (1, 0), (1, 0)] := rfl

/-- Decompressed witness sequence `B` of length `38` for `p = 19`. -/
@[expose] def seedWitnessB19 : ZMod 38 → ℂ := seedTableB 19 seedHalf19

/-- Definitional unfolding of `seedWitnessB19`. -/
theorem seedWitnessB19_def : seedWitnessB19 = seedTableB 19 seedHalf19 := rfl

/-- Kernel-checked `rfl` certificate for `(decompressedA 19 1, seedWitnessB19)`. -/
theorem checkQuatLPList_seedWitness_19 :
    checkQuatLPList 38 (decompressedAList 19) (decompressedBList seedHalf19) = true := by rfl

/-- `seedWitnessB19` is a quaternary sequence. -/
theorem isQuaternarySeq_seedWitnessB19 : IsQuaternarySeq seedWitnessB19 :=
  isQuaternarySeq_seedTableB 19 (by decide) (by rfl)

/-- `(decompressedA 19 1, seedWitnessB19)` is a quaternary Legendre pair of length `38`. -/
theorem isLegendrePair_seedWitness_19 :
    have : Fact (Nat.Prime 19) := ⟨by decide⟩
    IsLegendrePair (decompressedA 19 1) seedWitnessB19 :=
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  isLegendrePair_decompressedA_seedTableB 19 checkQuatLPList_seedWitness_19

/-- The $2$-compression of `seedWitnessB19` is `seedB 19`. -/
theorem compressTwo_seedWitnessB19 : compressTwo seedWitnessB19 = seedB 19 :=
  compressTwo_seedTableB 19 (by decide) (by rfl)

/-- `seedWitnessB19` satisfies `IsAntisymmetricDecompB 19`. -/
theorem isAntisymmetricDecompB_seedWitnessB19 : IsAntisymmetricDecompB 19 seedWitnessB19 :=
  isAntisymmetricDecompB_seedTableB 19 (by decide) (by rfl)

/-- Applying `evenLegendreHadamard` at `p = 19` yields a quaternary Hadamard matrix of
order `78`. -/
theorem isQuaternaryHadamard_seedWitness_19 :
    have : Fact (Nat.Prime 19) := ⟨by decide⟩
    IsQuaternaryHadamard
      (evenLegendreHadamard (decompressedA 19 1) seedWitnessB19) :=
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  isQuaternaryHadamard_evenLegendreHadamard_seedTable 19 checkQuatLPList_seedWitness_19

/-- Existence of a binary Hadamard matrix of order `156` from the `p = 19` seed witness. -/
theorem exists_isBinaryHadamard_seedWitness_19 :
    ∃ H : Matrix (Fin 156) (Fin 156) ℝ, IsBinaryHadamard H :=
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  exists_isBinaryHadamard_seedTable 19 checkQuatLPList_seedWitness_19

/-! #### Prime `p = 31` (`ℓ = 62`) -/

/-- Half-sequence `[1, -1, 1, -1, -1, -i, -1, -i, -i, -1, i, i, -i, -1, -1]` for the `p = 31`
antisymmetric $2$-decompression construction. -/
@[expose] def seedHalf31 : List (ℤ × ℤ) :=
  [(1, 0), (-1, 0), (1, 0), (-1, 0), (-1, 0), (0, -1), (-1, 0), (0, -1), (0, -1), (-1, 0),
    (0, 1), (0, 1), (0, -1), (-1, 0), (-1, 0)]

/-- Definitional unfolding of `seedHalf31`. -/
theorem seedHalf31_def :
    seedHalf31 =
      [(1, 0), (-1, 0), (1, 0), (-1, 0), (-1, 0), (0, -1), (-1, 0), (0, -1), (0, -1), (-1, 0),
        (0, 1), (0, 1), (0, -1), (-1, 0), (-1, 0)] := rfl

/-- Decompressed witness sequence `B` of length `62` for `p = 31`. -/
@[expose] def seedWitnessB31 : ZMod 62 → ℂ := seedTableB 31 seedHalf31

/-- Definitional unfolding of `seedWitnessB31`. -/
theorem seedWitnessB31_def : seedWitnessB31 = seedTableB 31 seedHalf31 := rfl

/-- Kernel-checked `rfl` certificate for `(decompressedA 31 1, seedWitnessB31)`. -/
theorem checkQuatLPList_seedWitness_31 :
    checkQuatLPList 62 (decompressedAList 31) (decompressedBList seedHalf31) = true := by rfl

/-- `seedWitnessB31` is a quaternary sequence. -/
theorem isQuaternarySeq_seedWitnessB31 : IsQuaternarySeq seedWitnessB31 :=
  isQuaternarySeq_seedTableB 31 (by decide) (by rfl)

/-- `(decompressedA 31 1, seedWitnessB31)` is a quaternary Legendre pair of length `62`. -/
theorem isLegendrePair_seedWitness_31 :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    IsLegendrePair (decompressedA 31 1) seedWitnessB31 :=
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  isLegendrePair_decompressedA_seedTableB 31 checkQuatLPList_seedWitness_31

/-- The $2$-compression of `seedWitnessB31` is `seedB 31`. -/
theorem compressTwo_seedWitnessB31 : compressTwo seedWitnessB31 = seedB 31 :=
  compressTwo_seedTableB 31 (by decide) (by rfl)

/-- `seedWitnessB31` satisfies `IsAntisymmetricDecompB 31`. -/
theorem isAntisymmetricDecompB_seedWitnessB31 : IsAntisymmetricDecompB 31 seedWitnessB31 :=
  isAntisymmetricDecompB_seedTableB 31 (by decide) (by rfl)

/-- Applying `evenLegendreHadamard` at `p = 31` yields a quaternary Hadamard matrix of
order `126`. -/
theorem isQuaternaryHadamard_seedWitness_31 :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    IsQuaternaryHadamard
      (evenLegendreHadamard (decompressedA 31 1) seedWitnessB31) :=
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  isQuaternaryHadamard_evenLegendreHadamard_seedTable 31 checkQuatLPList_seedWitness_31

/-- Existence of a binary Hadamard matrix of order `252` from the `p = 31` seed witness. -/
theorem exists_isBinaryHadamard_seedWitness_31 :
    ∃ H : Matrix (Fin 252) (Fin 252) ℝ, IsBinaryHadamard H :=
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  exists_isBinaryHadamard_seedTable 31 checkQuatLPList_seedWitness_31

/-! #### Prime `p = 41` (`ℓ = 82`) -/

/-- Half-sequence `[1, 1, -i, 1, -1, -i, -1, i, 1, i, 1, -i, i, i, i, -i, 1, 1, -1, -i]` for the
`p = 41` antisymmetric $2$-decompression construction. -/
@[expose] def seedHalf41 : List (ℤ × ℤ) :=
  [(1, 0), (1, 0), (0, -1), (1, 0), (-1, 0), (0, -1), (-1, 0), (0, 1), (1, 0), (0, 1),
   (1, 0), (0, -1), (0, 1), (0, 1), (0, 1), (0, -1), (1, 0), (1, 0), (-1, 0), (0, -1)]

/-- Definitional unfolding of `seedHalf41`. -/
theorem seedHalf41_def :
    seedHalf41 =
      [(1, 0), (1, 0), (0, -1), (1, 0), (-1, 0), (0, -1), (-1, 0), (0, 1), (1, 0), (0, 1),
       (1, 0), (0, -1), (0, 1), (0, 1), (0, 1), (0, -1), (1, 0), (1, 0), (-1, 0), (0, -1)] := rfl

/-- Decompressed witness sequence `B` of length `82` for `p = 41`. -/
@[expose] def seedWitnessB41 : ZMod 82 → ℂ := seedTableB 41 seedHalf41

/-- Definitional unfolding of `seedWitnessB41`. -/
theorem seedWitnessB41_def : seedWitnessB41 = seedTableB 41 seedHalf41 := rfl

/-- Kernel-checked `rfl` certificate for `(decompressedA 41 1, seedWitnessB41)`. -/
theorem checkQuatLPList_seedWitness_41 :
    checkQuatLPList 82 (decompressedAList 41) (decompressedBList seedHalf41) = true := by rfl

/-- `seedWitnessB41` is a quaternary sequence. -/
theorem isQuaternarySeq_seedWitnessB41 : IsQuaternarySeq seedWitnessB41 :=
  isQuaternarySeq_seedTableB 41 (by decide) (by rfl)

/-- `(decompressedA 41 1, seedWitnessB41)` is a quaternary Legendre pair of length `82`. -/
theorem isLegendrePair_seedWitness_41 :
    have : Fact (Nat.Prime 41) := ⟨by decide⟩
    IsLegendrePair (decompressedA 41 1) seedWitnessB41 :=
  have : Fact (Nat.Prime 41) := ⟨by decide⟩
  isLegendrePair_decompressedA_seedTableB 41 checkQuatLPList_seedWitness_41

/-- The $2$-compression of `seedWitnessB41` is `seedB 41`. -/
theorem compressTwo_seedWitnessB41 : compressTwo seedWitnessB41 = seedB 41 :=
  compressTwo_seedTableB 41 (by decide) (by rfl)

/-- `seedWitnessB41` satisfies `IsAntisymmetricDecompB 41`. -/
theorem isAntisymmetricDecompB_seedWitnessB41 : IsAntisymmetricDecompB 41 seedWitnessB41 :=
  isAntisymmetricDecompB_seedTableB 41 (by decide) (by rfl)

/-- Applying `evenLegendreHadamard` at `p = 41` yields a quaternary Hadamard matrix of
order `166`. -/
theorem isQuaternaryHadamard_seedWitness_41 :
    have : Fact (Nat.Prime 41) := ⟨by decide⟩
    IsQuaternaryHadamard
      (evenLegendreHadamard (decompressedA 41 1) seedWitnessB41) :=
  have : Fact (Nat.Prime 41) := ⟨by decide⟩
  isQuaternaryHadamard_evenLegendreHadamard_seedTable 41 checkQuatLPList_seedWitness_41

/-- Existence of a binary Hadamard matrix of order `332` from the `p = 41` seed witness. -/
theorem exists_isBinaryHadamard_seedWitness_41 :
    ∃ H : Matrix (Fin 332) (Fin 332) ℝ, IsBinaryHadamard H :=
  have : Fact (Nat.Prime 41) := ⟨by decide⟩
  exists_isBinaryHadamard_seedTable 41 checkQuatLPList_seedWitness_41

end PrimeWitnesses

/-! ### 3. Half-Length DFT Discrepancy Witness (`p = 3`) -/

section HalfLengthDftDiscrepancy

/-- On the genuine `p = 3` table sequence `seedWitnessB3` (which forms a quaternary Legendre pair
with `decompressedA 3 1` and $2$-decompresses `seedB 3`), `DFT(seedWitnessB3, 3) = -3 - i`,
matching `(-3)^2 + (-1)^2 = 10 = 4 * 3 - 2` and `Odd (-3) ∧ Odd (-1)`. -/
theorem dftPos_seedWitnessB3_half :
    dftPos seedWitnessB3 (3 : ZMod 6) = -3 - Complex.I := by
  have hb0 : seedWitnessB3 0 = 1 := seedTableB_zero 3 seedHalf3
  have hbp : seedWitnessB3 ((3 : ℕ) : ZMod (2 * 3)) = Complex.I :=
    seedTableB_half 3 (by decide) (by rfl)
  have hdft := dftPos_decompressedB_half_b0_eq (p := 3) (by decide)
    isAntisymmetricDecompB_seedWitnessB3 hb0 hbp
  have hb1 : seedWitnessB3 ((1 : ℕ) : ZMod 6) = 1 := by
    rw [seedWitnessB3_def, seedTableB_def, ofListSeq_natCast_of_lt (2 * 3) _ (by omega)]
    simp [decompressedBList, seedHalf3]
  change dftPos seedWitnessB3 ((3 : ℕ) : ZMod (2 * 3)) = -3 - Complex.I
  rw [hdft, show (3 - 1) / 2 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton]
  change (1 : ℂ) - Complex.I + 4 * ((-1 : ℂ) ^ 1 * seedWitnessB3 ((1 : ℕ) : ZMod 6)) =
    -3 - Complex.I
  rw [hb1]; ring

/-- `PSD(seedWitnessB3, 3) = 10 = 4 * 3 - 2`, matching `(-3)^2 + (-1)^2 = 10`. -/
theorem psd_seedWitnessB3_half : psd seedWitnessB3 (3 : ZMod 6) = 10 := by
  rw [psd_def, dftPos_seedWitnessB3_half, ← Complex.normSq_eq_norm_sq,
    show (-3 : ℂ) - Complex.I = (-3 : ℝ) + (-1 : ℝ) * Complex.I by push_cast; ring,
    Complex.normSq_add_mul_I]
  norm_num

/-- The unalternated difference sum `∑ j < 3, (seedWitnessB3 j - seedWitnessB3 (j + 3))`
omitting `(-1)^j` evaluates to `1 - i`. -/
theorem sum_diff_seedWitnessB3_eq :
    ∑ j ∈ Finset.range 3,
        (seedWitnessB3 (j : ZMod 6) - seedWitnessB3 ((j + 3 : ℕ) : ZMod 6)) =
      1 - Complex.I := by
  have hv (k : ℕ) (hk : k < 6) : seedWitnessB3 (k : ZMod 6) =
      pairToComplex ((decompressedBList seedHalf3)[k]?.getD (0, 0)) := by
    rw [seedWitnessB3_def, seedTableB_def, ofListSeq_natCast_of_lt (2 * 3) _ hk]; rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hv 0 (by omega), hv 1 (by omega), hv 2 (by omega),
    hv 3 (by omega), hv 4 (by omega), hv 5 (by omega)]
  simp [decompressedBList, seedHalf3, pairToComplex]; ring

/-- Counterexample witnessing that `DFT(seedWitnessB3, 3)` differs from the unalternated
difference sum `∑ j < 3, (seedWitnessB3 j - seedWitnessB3 (j + 3))` (`-3 - i ≠ 1 - i`). -/
theorem dftPos_seedWitnessB3_half_ne_sum_diff :
    dftPos seedWitnessB3 (3 : ZMod 6) ≠
      ∑ j ∈ Finset.range 3,
        (seedWitnessB3 (j : ZMod 6) - seedWitnessB3 ((j + 3 : ℕ) : ZMod 6)) := by
  rw [dftPos_seedWitnessB3_half, sum_diff_seedWitnessB3_eq]
  intro h; have hre := congrArg Complex.re h; norm_num at hre

end HalfLengthDftDiscrepancy

end Papers.arxiv_2212_10953
