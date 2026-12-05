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

public import Papers.arxiv_2212_10953.SeedWitnesses
public import Papers.arxiv_2212_10953.SmallEvenWitnesses

/-!
# Unified Even-Length Existence (`2 ≤ ℓ ≤ 26`) and Hadamard Order Corollaries

Combines the nine small even constructions (`ℓ ∈ {2, 4, 8, 12, 16, 18, 20, 22, 24}`) from
`Papers.arxiv_2212_10953.SmallEvenWitnesses` with the four prime-seed constructions
(`ℓ = 2 * p` for `p ∈ {3, 5, 7, 13}`, giving `ℓ = 6, 10, 14, 26`) from
`Papers.arxiv_2212_10953.SeedWitnesses` to establish unconditional existence of balanced
quaternary Legendre pairs for all even lengths `2 ≤ ℓ ≤ 26`, quaternary Hadamard matrices for all
even orders `2 ≤ n ≤ 54`, and binary Hadamard matrices for all orders `8 * k + 4` (`1 ≤ k ≤ 13`),
along with an explicit `ℤ[i]` counterexample to the associate-prime congruence step in Section 4.

## Main declarations

- `exists_balanced_quaternaryLegendrePair_even_le_26`: balanced quaternary Legendre pairs exist
  for every positive even length `ℓ ≤ 26`.
- `exists_quaternaryLegendrePair_even_le_24`: corollary for all positive even lengths `ℓ ≤ 24`.
- `exists_isQuaternaryHadamard_two_mul_add_two_of_even_le_26`: quaternary Hadamard matrices of
  order `2 * ℓ + 2` for every positive even `ℓ ≤ 26`.
- `exists_isQuaternaryHadamard_even_le_54`: quaternary Hadamard matrices of every positive even
  order `n ≤ 54`.
- `exists_isBinaryHadamard_eight_mul_add_four_le_108`: binary Hadamard matrices of order
  `8 * k + 4` for all `1 ≤ k ≤ 13` (plus `order = 4` via `hadamardTwo`).
- `gaussianInt_mod_oneAddI_and_oneSubI_not_dvd_two`: compiling `ℤ[i]` witness showing
  `(1 + i) ∣ z - (1 + i)` and `(1 - i) ∣ z - (1 + i)` do not imply `2 ∣ z - (1 + i)`.

## Source correspondence

- `main.tex` (`arXiv:2212.10953`):
  - Abstract (lines 58), Section 1 (lines 113–118), and Section 5 (line 603):
    `exists_balanced_quaternaryLegendrePair_even_le_26`,
    `exists_quaternaryLegendrePair_even_le_24`.
  - Section 1 (lines 106–107) and Section 2 (lines 204–205):
    `exists_isQuaternaryHadamard_two_mul_add_two_of_even_le_26`,
    `exists_isQuaternaryHadamard_even_le_54`,
    `exists_isBinaryHadamard_eight_mul_add_four_le_108`.
  - Section 4 (lines 428–434): `gaussianInt_mod_oneAddI_and_oneSubI_not_dvd_two`.

## Formalization notes

- `main.tex` (`arXiv:2212.10953`), lines 428–434: the proof of
  `\label{comprcond}` part 2 asserts `DFT(B, ℓ/4) ≡ 1 + i (mod 2)` from congruences modulo
  `1 + i` and `1 - i`, overlooking that `1 + i = i * (1 - i)` are associates generating the same
  ideal in `ℤ[i]` (`gaussianInt_mod_oneAddI_and_oneSubI_not_dvd_two` at `z = 0`).
-/

public section

namespace Papers.arxiv_2212_10953

open ZMod Matrix
open scoped BigOperators

/-! ### 1. Unified Even-Length Existence (`2 ≤ ℓ ≤ 26`) -/

private lemma exists_balanced_prime_seed (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (half : List (ℤ × ℤ))
    (hchk : checkQuatLPList (2 * p) (decompressedAList p) (decompressedBList half) = true) :
    ∃ A B : ZMod (2 * p) → ℂ, IsQuaternarySeq A ∧ IsQuaternarySeq B ∧ IsLegendrePair A B ∧
      ∑ j : ZMod (2 * p), A j = 0 ∧ ∑ j : ZMod (2 * p), B j = 1 + Complex.I := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hlen : half.length = (p - 1) / 2 := by
    have hlenB := length_right_of_checkQuatLPList hchk
    rw [length_decompressedBList] at hlenB
    omega
  have hhalf : checkQuatSeqList ((p - 1) / 2) half = true := by
    rw [checkQuatSeqList_def, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    refine ⟨hlen, fun x hx ↦ ?_⟩
    rw [checkQuatLPList_def, Bool.and_eq_true, Bool.and_eq_true] at hchk
    have hseq := hchk.1.2
    rw [checkQuatSeqList_def, Bool.and_eq_true, List.all_eq_true] at hseq
    refine hseq.2 x ?_
    simp [decompressedBList_def, hx]
  exact ⟨decompressedA p 1, seedTableB p half,
    isQuaternarySeq_decompressedA (p := p) (Or.inr (Or.inl rfl)),
    isQuaternarySeq_seedTableB p hp_odd hhalf,
    isLegendrePair_decompressedA_seedTableB p hchk,
    sum_decompressedA_one p hp2, sum_seedTableB p hp_odd hlen⟩

/-- **Unified even-length existence (`2 ≤ ℓ ≤ 26`)**: for every positive even integer `ℓ ≤ 26`,
there exists a balanced quaternary Legendre pair `(A, B)` of length `ℓ` with `∑ A = 0` and
`∑ B = 1 + i`. -/
theorem exists_balanced_quaternaryLegendrePair_even_le_26 (ℓ : ℕ) [NeZero ℓ] (hℓ_even : Even ℓ)
    (hℓ_le : ℓ ≤ 26) :
    ∃ A B : ZMod ℓ → ℂ, IsQuaternarySeq A ∧ IsQuaternarySeq B ∧ IsLegendrePair A B ∧
      ∑ j : ZMod ℓ, A j = 0 ∧ ∑ j : ZMod ℓ, B j = 1 + Complex.I := by
  have hℓ_pos : 0 < ℓ := NeZero.pos ℓ
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hℓ_even
  have hk_cases :
      k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
        k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases hk_cases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨evenA2, evenB2, isQuaternarySeq_evenA2, isQuaternarySeq_evenB2,
      isLegendrePair_even_2, sum_evenA2, sum_evenB2⟩
  · exact ⟨evenA4, evenB4, isQuaternarySeq_evenA4, isQuaternarySeq_evenB4,
      isLegendrePair_even_4, sum_evenA4, sum_evenB4⟩
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact exists_balanced_prime_seed 3 (by decide) seedHalf3 checkQuatLPList_seedWitness_3
  · exact ⟨evenA8, evenB8, isQuaternarySeq_evenA8, isQuaternarySeq_evenB8,
      isLegendrePair_even_8, sum_evenA8, sum_evenB8⟩
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact exists_balanced_prime_seed 5 (by decide) seedHalf5 checkQuatLPList_seedWitness_5
  · exact ⟨evenA12, evenB12, isQuaternarySeq_evenA12, isQuaternarySeq_evenB12,
      isLegendrePair_even_12, sum_evenA12, sum_evenB12⟩
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact exists_balanced_prime_seed 7 (by decide) seedHalf7 checkQuatLPList_seedWitness_7
  · exact ⟨evenA16, evenB16, isQuaternarySeq_evenA16, isQuaternarySeq_evenB16,
      isLegendrePair_even_16, sum_evenA16, sum_evenB16⟩
  · exact ⟨evenA18, evenB18, isQuaternarySeq_evenA18, isQuaternarySeq_evenB18,
      isLegendrePair_even_18, sum_evenA18, sum_evenB18⟩
  · exact ⟨evenA20, evenB20, isQuaternarySeq_evenA20, isQuaternarySeq_evenB20,
      isLegendrePair_even_20, sum_evenA20, sum_evenB20⟩
  · exact ⟨evenA22, evenB22, isQuaternarySeq_evenA22, isQuaternarySeq_evenB22,
      isLegendrePair_even_22, sum_evenA22, sum_evenB22⟩
  · exact ⟨evenA24, evenB24, isQuaternarySeq_evenA24, isQuaternarySeq_evenB24,
      isLegendrePair_even_24, sum_evenA24, sum_evenB24⟩
  · have : Fact (Nat.Prime 13) := ⟨by decide⟩
    exact exists_balanced_prime_seed 13 (by decide) seedHalf13 checkQuatLPList_seedWitness_13

/-- Existence of balanced quaternary Legendre pairs for all positive even lengths `ℓ ≤ 24`. -/
theorem exists_quaternaryLegendrePair_even_le_24 (ℓ : ℕ) [NeZero ℓ] (hℓ_even : Even ℓ)
    (hℓ_le : ℓ ≤ 24) :
    ∃ A B : ZMod ℓ → ℂ, IsQuaternarySeq A ∧ IsQuaternarySeq B ∧ IsLegendrePair A B := by
  obtain ⟨A, B, hA, hB, hAB, _, _⟩ :=
    exists_balanced_quaternaryLegendrePair_even_le_26 ℓ hℓ_even (by omega)
  exact ⟨A, B, hA, hB, hAB⟩

/-- Compiling Gaussian-integer witness for the associate-ideal congruence property:
`(1 + i) ∣ z - (1 + i)` and `(1 - i) ∣ z - (1 + i)` both hold at `z = 0`, yet `2 ∤ z - (1 + i)`
in `ℤ[i]` because `1 + i = i * (1 - i)` are associates rather than coprime primes. -/
theorem gaussianInt_mod_oneAddI_and_oneSubI_not_dvd_two :
    let z : GaussianInt := 0
    (⟨1, 1⟩ : GaussianInt) ∣ z - ⟨1, 1⟩ ∧
      (⟨1, -1⟩ : GaussianInt) ∣ z - ⟨1, 1⟩ ∧
      ¬ (2 : GaussianInt) ∣ z - ⟨1, 1⟩ := by
  refine ⟨⟨-1, by ext <;> simp⟩, ⟨⟨0, -1⟩, by ext <;> simp⟩, ?_⟩
  rintro ⟨⟨a, b⟩, h⟩
  have hre := congrArg Zsqrtd.re h
  simp at hre
  omega

/-! ### 2. Quaternary and Binary Hadamard Order Corollaries -/

/-- Every positive even length `ℓ ≤ 26` yields a quaternary Hadamard matrix of order `2 * ℓ + 2`.
-/
theorem exists_isQuaternaryHadamard_two_mul_add_two_of_even_le_26 (ℓ : ℕ) [NeZero ℓ]
    (hℓ_even : Even ℓ) (hℓ_le : ℓ ≤ 26) :
    ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ, Matrix.IsQuaternaryHadamard H := by
  obtain ⟨A, B, hA, hB, hAB, _, _⟩ :=
    exists_balanced_quaternaryLegendrePair_even_le_26 ℓ hℓ_even hℓ_le
  exact exists_isQuaternaryHadamard_of_isLegendrePair hA hB hAB

/-- Every positive even integer `n ≤ 54` is the order of a quaternary Hadamard matrix (combining
`hadamardTwo`, the Legendre-pair block construction for `2 ≤ ℓ ≤ 26`, and Kronecker doubling). -/
theorem exists_isQuaternaryHadamard_even_le_54 (n : ℕ) (hn_pos : 0 < n) (hn_even : Even n)
    (hn_le : n ≤ 54) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, Matrix.IsQuaternaryHadamard H := by
  revert hn_pos hn_even hn_le
  refine Nat.strong_induction_on n (fun n ih hn_pos hn_even hn_le ↦ ?_)
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hn_even
  have hm_pos : 0 < m := by omega
  by_cases hm1 : m = 1
  · subst hm1
    exact ⟨hadamardTwo, isQuaternaryHadamard_hadamardTwo⟩
  · rcases Nat.even_or_odd m with hm_even | hm_odd
    · obtain ⟨H, hH⟩ := ih m (by omega) hm_pos hm_even (by omega)
      exact ⟨_, IsQuaternaryHadamard.kronecker_fin isQuaternaryHadamard_hadamardTwo hH⟩
    · let ℓ : ℕ := m - 1
      have hℓ_pos : 0 < ℓ := by omega
      have : NeZero ℓ := ⟨hℓ_pos.ne'⟩
      have hℓ_even : Even ℓ := by
        obtain ⟨k, hk⟩ := hm_odd
        exact ⟨k, by omega⟩
      obtain ⟨H, hH⟩ := exists_isQuaternaryHadamard_two_mul_add_two_of_even_le_26 ℓ hℓ_even
        (by omega)
      have heq : 2 * ℓ + 2 = 2 * m := by omega
      exact ⟨Matrix.reindex (finCongr heq) (finCongr heq) H,
        hH.reindex (finCongr heq) (finCongr heq)⟩

/-- Every order `8 * k + 4` with `1 ≤ k ≤ 13` (i.e., `12, 20, ..., 108`) admits a binary Hadamard
matrix via Cohn's doubling theorem applied to the `ℓ = 2 * k` (`2 ≤ ℓ ≤ 26`) constructions. -/
theorem exists_isBinaryHadamard_eight_mul_add_four_le_108 (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 13) :
    ∃ H : Matrix (Fin (8 * k + 4)) (Fin (8 * k + 4)) ℝ, IsBinaryHadamard H := by
  let ℓ : ℕ := 2 * k
  have : NeZero ℓ := ⟨by omega⟩
  obtain ⟨A, B, hA, hB, hAB, _, _⟩ :=
    exists_balanced_quaternaryLegendrePair_even_le_26 ℓ ⟨k, by omega⟩ (by omega)
  obtain ⟨H, hH⟩ := exists_isBinaryHadamard_of_isLegendrePair hA hB hAB
  have heq : 4 * ℓ + 4 = 8 * k + 4 := by omega
  exact ⟨Matrix.reindex (finCongr heq) (finCongr heq) H,
    hH.reindex (finCongr heq) (finCongr heq)⟩

end Papers.arxiv_2212_10953
