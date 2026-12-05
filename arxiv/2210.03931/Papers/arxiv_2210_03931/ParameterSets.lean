module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Ž. Djoković, "A few new orders for
   D-optimal matrices", arXiv:2210.03931, https://arxiv.org/abs/2210.03931. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DOptimal
public import PaperLib.LinearAlgebra.Matrix.EhlichBound
public import PaperLib.Combinatorics.DifferenceSet.Supplementary
public import PaperLib.Combinatorics.DifferenceSet.KoukouvinosSeries
public import PaperLib.Combinatorics.BlockDesign.BrouwerDesign

/-!
# D-Optimal Parameter Sets, Bounds, Table 1, and Infinite Series (`arXiv:2210.03931v1` §§1–2)

This module formalizes Sections 1 and 2 of Dragomir Ž. Djoković, *"A few new orders for D-optimal
matrices"* (`arXiv:2210.03931v1`), covering the Hadamard D-optimality regime, the Ehlich–Wojtas
and Ehlich–Cohn bounds for `m ≡ 2 [MOD 4]`, the two-block commuting array and Gram bridge from
D-optimal two-block supplementary difference families, the `(x, y)` normalization bijection,
Conjecture 1, the complete characterization of all 40 normalized D-optimal parameter sets with
`100 < v < 200` (Table 1), and the Koukouvinos–Kounias–Seberry (KKS) and Whiteman infinite
series of D-optimal matrices.

## Main declarations

- `isDOptimal_hadamard_one`, `isDOptimal_hadamard_two`, `isDOptimal_hadamard_four_dvd`:
  Hadamard characterizations of D-optimality (`main.tex:65-66`).
- `maxPmOneDet_two_mul_le`, `maxPmOneDet_two_mul_lt_of_not_sum_two_sq`:
  Ehlich–Wojtas upper bound and Ehlich–Cohn strict inequality (`main.tex:67-69`).
- `Papers.«arxiv-2210.03931».Conjecture1`, `Papers.«arxiv-2210.03931».conjecture1_iff_normalized`:
  D-optimal two-block difference-family existence conjecture (`main.tex:126-129`).
- `Papers.«arxiv-2210.03931».isDOptimalMatrix_twoBlockArray_of_comm_gram`,
  `Papers.«arxiv-2210.03931».isDOptimalMatrix_twoBlockArray_of_df`,
  `Papers.«arxiv-2210.03931».isDOptimalMatrix_twoBlockArray_of_df_zmod`:
  D-optimality and Ehlich-bound attainment from D-optimal difference families (`main.tex:72-116`).
- `Papers.«arxiv-2210.03931».exists_normalized_paramSet_of_dOptimal`:
  normalization symmetries of D-optimal parameter sets (`main.tex:95-97`).
- `Papers.«arxiv-2210.03931».table1Params`,
  `Papers.«arxiv-2210.03931».table1Params_length_and_nodup`,
  `Papers.«arxiv-2210.03931».mem_table1Params_iff`:
  exact bijection listing all 40 normalized D-optimal parameter sets with `100 < v < 200`.
- `Papers.«arxiv-2210.03931».fastZModCrossDiffCubeSum_def`:
  kernel-fast cross-difference cube-sum evaluator for `ZMod v`.
- `Papers.«arxiv-2210.03931».exists_isDOptimalMatrix_kks_series`: KKS infinite series of cyclic
  D-optimal designs and D-optimal matrices of order `2(1 + q + q^2)` (`main.tex:197-200`).
- `Papers.«arxiv-2210.03931».exists_brouwer_sbibd`,
  `Papers.«arxiv-2210.03931».isDOptimalMatrix_whitemanArray_of_sbibd`,
  `Papers.«arxiv-2210.03931».exists_isDOptimalMatrix_whiteman_series`: Brouwer symmetric designs,
  Whiteman's unconditional SBIBD-to-D-optimal matrix theorem, and the Whiteman infinite series of
  D-optimal matrices of order `2(1 + 2q + 2q^2)` (`main.tex:202-216`).

## Source correspondence

- `main.tex` (`arXiv:2210.03931v1`):
  `\label{uvod}` (`main.tex:58-148`), Eq. `\label{mat-M}`, Eq. `\label{ABjedn}`,
  Eqs. `\label{par-v}`–`\label{par-l}`, Conjecture 1 (`main.tex:126-129`),
  and `\label{100-200}` (`main.tex:150-219`, Table 1).
-/

public section

namespace Papers.arxiv_2210_03931

open Matrix Finset

section Preliminaries

/-- D-optimality characterization at order `m = 1` (`main.tex:65-66`). -/
theorem isDOptimal_hadamard_one {M : Matrix (Fin 1) (Fin 1) ℤ} :
    M.IsDOptimalMatrix ↔ M.IsHadamard ∧ 0 < M.det :=
  Matrix.isDOptimalMatrix_fin_one_iff

/-- D-optimality characterization at order `m = 2` (`main.tex:65-66`). -/
theorem isDOptimal_hadamard_two {M : Matrix (Fin 2) (Fin 2) ℤ} :
    M.IsDOptimalMatrix ↔ M.IsHadamard ∧ 0 < M.det :=
  Matrix.isDOptimalMatrix_fin_two_iff

/-- Conditional on Hadamard's conjecture at `m / 4`, D-optimal matrices of positive order `4 ∣ m`
are precisely Hadamard matrices with positive determinant (`main.tex:65-66`). -/
theorem isDOptimal_hadamard_four_dvd {m : ℕ} (hm : 0 < m) (h4 : 4 ∣ m)
    (hconj : Matrix.HadamardConjectureAt (m / 4)) {M : Matrix (Fin m) (Fin m) ℤ} :
    M.IsDOptimalMatrix ↔ M.IsHadamard ∧ 0 < M.det :=
  Matrix.isDOptimalMatrix_of_four_dvd_iff hm h4 hconj

/-- Ehlich–Wojtas determinant upper bound `α_{2v} ≤ 2^v (2v - 1)(v - 1)^{v - 1}` for odd `v`
(`main.tex:67-69`). -/
theorem maxPmOneDet_two_mul_le {v : ℕ} (hv : Odd v) :
    Matrix.maxPmOneDet (2 * v) ≤ Matrix.ehlichBound v :=
  Matrix.maxPmOneDet_two_mul_le_ehlichBound hv

/-- Strict inequality `α_{2v} < 2^v (2v - 1)(v - 1)^{v - 1}` when `2v - 1` is not a sum of two
squares (`main.tex:68-69`). -/
theorem maxPmOneDet_two_mul_lt_of_not_sum_two_sq {v : ℕ} (hv : Odd v)
    (hno : ¬ ∃ a b : ℤ, a ^ 2 + b ^ 2 = 2 * (v : ℤ) - 1) :
    Matrix.maxPmOneDet (2 * v) < Matrix.ehlichBound v :=
  Matrix.maxPmOneDet_two_mul_lt_ehlichBound_of_not_sum_two_sq hv hno

/-- Commuting `{±1}`-blocks `A, B` of odd order `v` satisfying `A * Aᵀ + B * Bᵀ = (2v - 2)I + 2J`
yield a D-optimal matrix `twoBlockArray A B` attaining `ehlichBound v` (`main.tex:72-85`). -/
theorem isDOptimalMatrix_twoBlockArray_of_comm_gram {n : Type*} [Fintype n] [DecidableEq n]
    {v : ℕ} (hv : Odd v) (hcard : Fintype.card n = v) {A B : Matrix n n ℤ}
    (hA : A.IsPmOneMatrix) (hB : B.IsPmOneMatrix) (hcomm : A * B = B * A)
    (hgram : A * Aᵀ + B * Bᵀ = (2 * (v : ℤ) - 2) • 1 + 2 • Matrix.allOnesSquare n ℤ) :
    (Matrix.twoBlockArray A B).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet (2 * v) = Matrix.ehlichBound v :=
  ⟨Matrix.isDOptimalMatrix_twoBlockArray_of_comm hv hcard hA hB hcomm hgram,
   Matrix.maxPmOneDet_two_mul_eq_ehlichBound_of_twoBlockArray hv hcard hA hB hcomm hgram⟩

/-- For any `(v; r, s; l)`-difference family `(X, Y)` in a finite abelian group `G` with
`l ≤ r + s` and `v = 2(r + s - l) + 1`, the Cayley `{±1}`-matrices `A = cayleyPmOneMatrix X`
and `B = cayleyPmOneMatrix Y` commute, satisfy both `A Aᵀ + B Bᵀ = (2v - 2)I + 2J` and
`Aᵀ A + Bᵀ B = (2v - 2)I + 2J`, make `twoBlockArray A B` D-optimal, and witness
`maxPmOneDet (2v) = ehlichBound v` (`main.tex:72-116`). -/
theorem isDOptimalMatrix_twoBlockArray_of_df {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {v r s l : ℕ} {X Y : Finset G}
    (hDF : Finset.IsTwoBlockDifferenceFamily v r s l X Y) (hl : l ≤ r + s)
    (hv : v = 2 * (r + s - l) + 1) :
    let A := Matrix.cayleyPmOneMatrix X
    let B := Matrix.cayleyPmOneMatrix Y
    A * B = B * A ∧
      A * Aᵀ + B * Bᵀ = (2 * (v : ℤ) - 2) • 1 + 2 • Matrix.allOnesSquare G ℤ ∧
      Aᵀ * A + Bᵀ * B = (2 * (v : ℤ) - 2) • 1 + 2 • Matrix.allOnesSquare G ℤ ∧
      (Matrix.twoBlockArray A B).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet (2 * v) = Matrix.ehlichBound v := by
  intro A B
  have hodd : Odd v := ⟨r + s - l, by omega⟩
  have hA : A.IsPmOneMatrix :=
    Matrix.isPmOneMatrix_iff.mpr (Matrix.cayleyPmOneMatrix_entry_eq_one_or_neg_one X)
  have hB : B.IsPmOneMatrix :=
    Matrix.isPmOneMatrix_iff.mpr (Matrix.cayleyPmOneMatrix_entry_eq_one_or_neg_one Y)
  have hcomm : A * B = B * A := Matrix.cayleyPmOneMatrix_mul_comm X Y
  have hgram₁ : A * Aᵀ + B * Bᵀ = (2 * (v : ℤ) - 2) • 1 + 2 • Matrix.allOnesSquare G ℤ := by
    simpa only [← Matrix.allOnesSquare_def] using
      Matrix.cayleyPmOneMatrix_mul_transpose_add hDF hl hv
  have hgram₂ : Aᵀ * A + Bᵀ * B = (2 * (v : ℤ) - 2) • 1 + 2 • Matrix.allOnesSquare G ℤ := by
    simpa only [← Matrix.allOnesSquare_def] using
      Matrix.cayleyPmOneMatrix_transpose_mul_add hDF hl hv
  have hopt := isDOptimalMatrix_twoBlockArray_of_comm_gram hodd hDF.card_group hA hB hcomm hgram₁
  exact ⟨hcomm, hgram₁, hgram₂, hopt.1, hopt.2⟩

/-- Cyclic `ZMod v` version of `isDOptimalMatrix_twoBlockArray_of_df` using row-circulant
`{±1}`-matrices `Matrix.circulantPmOneMatrix X` and `Matrix.circulantPmOneMatrix Y`
(`main.tex:113-116`). -/
theorem isDOptimalMatrix_twoBlockArray_of_df_zmod {v r s l : ℕ} [NeZero v]
    {X Y : Finset (ZMod v)} (hDF : Finset.IsTwoBlockDifferenceFamily v r s l X Y)
    (hl : l ≤ r + s) (hv : v = 2 * (r + s - l) + 1) :
    let A := Matrix.circulantPmOneMatrix X
    let B := Matrix.circulantPmOneMatrix Y
    A * B = B * A ∧
      A * Aᵀ + B * Bᵀ = (2 * (v : ℤ) - 2) • 1 + 2 • Matrix.allOnesSquare (Fin v) ℤ ∧
      Aᵀ * A + Bᵀ * B = (2 * (v : ℤ) - 2) • 1 + 2 • Matrix.allOnesSquare (Fin v) ℤ ∧
      (Matrix.twoBlockArray A B).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet (2 * v) = Matrix.ehlichBound v := by
  intro A B
  have hodd : Odd v := ⟨r + s - l, by omega⟩
  have hA : A.IsPmOneMatrix :=
    Matrix.isPmOneMatrix_iff.mpr (Matrix.circulantPmOneMatrix_entry_eq_one_or_neg_one X)
  have hB : B.IsPmOneMatrix :=
    Matrix.isPmOneMatrix_iff.mpr (Matrix.circulantPmOneMatrix_entry_eq_one_or_neg_one Y)
  have hcomm : A * B = B * A := Matrix.circulantPmOneMatrix_mul_comm X Y
  have hgram₁ :
      A * Aᵀ + B * Bᵀ = (2 * (v : ℤ) - 2) • 1 + 2 • Matrix.allOnesSquare (Fin v) ℤ := by
    simpa only [← Matrix.allOnesSquare_def] using
      Matrix.circulantPmOneMatrix_mul_transpose_add hDF hl hv
  have hgram₂ :
      Aᵀ * A + Bᵀ * B = (2 * (v : ℤ) - 2) • 1 + 2 • Matrix.allOnesSquare (Fin v) ℤ := by
    simpa only [← Matrix.allOnesSquare_def] using
      Matrix.circulantPmOneMatrix_transpose_mul_add hDF hl hv
  have hopt := isDOptimalMatrix_twoBlockArray_of_comm_gram hodd (Fintype.card_fin v) hA hB
    hcomm hgram₁
  exact ⟨hcomm, hgram₁, hgram₂, hopt.1, hopt.2⟩

/-- Explicit `v = 2(r + s - l) + 1` variant for `IsDOptimalDFParamSet v r s l`. -/
theorem isDOptimalMatrix_twoBlockArray_of_paramSet_zmod {v r s l : ℕ} [NeZero v]
    {X Y : Finset (ZMod v)} (hP : Finset.IsDOptimalDFParamSet v r s l)
    (hDF : Finset.IsTwoBlockDifferenceFamily v r s l X Y) :
    (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix X)
      (Matrix.circulantPmOneMatrix Y)).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet (2 * v) = Matrix.ehlichBound v := by
  have hp := Finset.isDOptimalDFParamSet_iff.mp hP
  have hres := isDOptimalMatrix_twoBlockArray_of_df_zmod hDF hp.2.2.2.2.1 hp.2.2.2.2.2
  exact ⟨hres.2.2.2.1, hres.2.2.2.2⟩

/-- Normalization symmetries (`swap` and `compl_left`) send any D-optimal parameter set to a
normalized D-optimal parameter set with the same `n = r + s - l` (`main.tex:95-97`). -/
theorem exists_normalized_paramSet_of_dOptimal {v r s l : ℕ}
    (h : Finset.IsDOptimalDFParamSet v r s l) :
    ∃ r' s' l' : ℕ, Finset.IsNormalizedDOptimalDFParamSet v r' s' l' ∧
      r' + s' - l' = r + s - l :=
  h.exists_normalized

/-- Bijection `(x, y) ↔ (v; r, s; l)` between `{p : ℕ × ℕ // p.2 ≤ p.1}` and normalized
D-optimal parameter sets (`main.tex:98-108`), together with the three trivial cases
`1 ≥ x ≥ y ≥ 0`. -/
theorem normalized_paramSet_bijection_and_trivial_cases :
    Finset.dOptimalParamOfPair 0 0 = (1, 0, 0, 0) ∧
      Finset.dOptimalParamOfPair 1 0 = (3, 1, 0, 0) ∧
      Finset.dOptimalParamOfPair 1 1 = (5, 1, 1, 0) ∧
      Function.Bijective (fun p : {p : ℕ × ℕ // p.2 ≤ p.1} ↦ Finset.dOptimalParamEquiv p) :=
  ⟨by rw [Finset.dOptimalParamOfPair_def]; decide,
   by rw [Finset.dOptimalParamOfPair_def]; decide,
   by rw [Finset.dOptimalParamOfPair_def]; decide,
   Finset.dOptimalParamEquiv.bijective⟩

/-- The two undecided normalized D-optimal parameter sets below `100` (`main.tex:118-121`). -/
theorem undecided_paramSets_below_100 :
    Finset.dOptimalParamOfPair 8 3 = (85, 39, 34, 31) ∧
      Finset.IsNormalizedDOptimalDFParamSet 85 39 34 31 ∧
      Finset.dOptimalParamOfPair 7 6 = (99, 43, 42, 36) ∧
      Finset.IsNormalizedDOptimalDFParamSet 99 43 42 36 := by
  have h83 : Finset.dOptimalParamOfPair 8 3 = (85, 39, 34, 31) := by
    rw [Finset.dOptimalParamOfPair_def]; decide
  have h76 : Finset.dOptimalParamOfPair 7 6 = (99, 43, 42, 36) := by
    rw [Finset.dOptimalParamOfPair_def]; decide
  refine ⟨h83, ?_, h76, ?_⟩
  · have h := Finset.isNormalizedDOptimalDFParamSet_dOptimalParamOfPair
      (x := 8) (y := 3) (by decide)
    rwa [h83] at h
  · have h := Finset.isNormalizedDOptimalDFParamSet_dOptimalParamOfPair
      (x := 7) (y := 6) (by decide)
    rwa [h76] at h

/-- Conjecture 1 of Djoković (`main.tex:126-129`): every D-optimal parameter set `(v; r, s; l)`
is realized by a two-block difference family over some finite abelian group of order `v`. -/
def Conjecture1 : Prop := Finset.DOptimalDifferenceFamilyConjecture

private lemma conjecture1_def : Conjecture1 = Finset.DOptimalDifferenceFamilyConjecture := by rfl

@[simp] private lemma conjecture1_iff :
    Conjecture1 ↔ Finset.DOptimalDifferenceFamilyConjecture := by rfl

/-- Conjecture 1 reduces equivalently to all normalized parameter sets `dOptimalParamOfPair x y`
with `y ≤ x`. -/
theorem conjecture1_iff_normalized :
    Conjecture1 ↔ ∀ x y : ℕ, y ≤ x → let q := Finset.dOptimalParamOfPair x y
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G) (X Y : Finset G),
        Finset.IsTwoBlockDifferenceFamily q.1 q.2.1 q.2.2.1 q.2.2.2 X Y :=
  Finset.dOptimalDifferenceFamilyConjecture_iff_normalized

/-- The 17 odd orders `v < 200` listed in `main.tex:135`. -/
def oddOrdersNoKnownBelow200 : List ℕ :=
  [99, 115, 123, 135, 141, 147, 153, 159, 163, 167, 169, 175, 177, 185, 187, 195, 199]

private lemma oddOrdersNoKnownBelow200_def : oddOrdersNoKnownBelow200 =
    [99, 115, 123, 135, 141, 147, 153, 159, 163, 167, 169, 175, 177, 185, 187, 195, 199] := by
  rfl

private theorem odd_sum_two_sq_witness (v : ℕ)
    (hv : v ∈ (189 :: oddOrdersNoKnownBelow200)) :
    Odd v ∧ v < 200 ∧ ∃ a b : ℤ, a ^ 2 + b ^ 2 = 2 * (v : ℤ) - 1 := by
  fin_cases hv
  · exact ⟨by decide, by decide, ⟨4, 19, by decide⟩⟩
  · exact ⟨by decide, by decide, ⟨1, 14, by decide⟩⟩
  · exact ⟨by decide, by decide, ⟨2, 15, by decide⟩⟩
  · exact ⟨by decide, by decide, ⟨7, 14, by decide⟩⟩
  · exact ⟨by decide, by decide, ⟨10, 13, by decide⟩⟩
  · exact ⟨by decide, by decide, ⟨5, 16, by decide⟩⟩
  · exact ⟨by decide, by decide, ⟨2, 17, by decide⟩⟩
  · exact ⟨by decide, by decide, ⟨4, 17, by decide⟩⟩
  · exact ⟨by decide, by decide, ⟨11, 14, by decide⟩⟩
  · exact ⟨by decide, by decide, ⟨1, 18, by decide⟩⟩
  · exact ⟨by decide, by decide, ⟨3, 18, by decide⟩⟩
  · exact ⟨by decide, by decide, ⟨9, 16, by decide⟩⟩
  · exact ⟨by decide, by decide, ⟨5, 18, by decide⟩⟩
  · exact ⟨by decide, by decide, ⟨8, 17, by decide⟩⟩
  · exact ⟨by decide, by decide, ⟨12, 15, by decide⟩⟩
  · exact ⟨by decide, by decide, ⟨7, 18, by decide⟩⟩
  · exact ⟨by decide, by decide, ⟨10, 17, by decide⟩⟩
  · exact ⟨by decide, by decide, ⟨6, 19, by decide⟩⟩

/-- All 17 orders in `main.tex:135` are odd integers below `200` for which `2v - 1` is a sum of two
squares, and `v = 189` also satisfies this property (`4^2 + 19^2 = 377`) while omitted from line
135 despite appearing in Table 1. -/
theorem oddOrdersNoKnownBelow200_valid_and_189_omitted :
    oddOrdersNoKnownBelow200.length = 17 ∧
      (∀ v ∈ oddOrdersNoKnownBelow200,
        Odd v ∧ v < 200 ∧ ∃ a b : ℤ, a ^ 2 + b ^ 2 = 2 * (v : ℤ) - 1) ∧
      (Odd 189 ∧ 189 < 200 ∧ (∃ a b : ℤ, a ^ 2 + b ^ 2 = 2 * (189 : ℤ) - 1) ∧
        189 ∉ oddOrdersNoKnownBelow200) := by
  refine ⟨by decide, fun v hv ↦ odd_sum_two_sq_witness v (List.mem_cons_of_mem 189 hv),
    by decide, by decide, ⟨4, 19, by decide⟩, by decide⟩

end Preliminaries

section Table1AndInfiniteSeries

/-- The 40 normalized D-optimal parameter sets `(v; r, s; l)` with `100 < v < 200` listed in
Table 1 (`main.tex:168-192`). -/
def table1Params : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (103, 46, 43, 38), (103, 48, 42, 39), (111, 51, 46, 42), (111, 55, 45, 45),
    (113, 49, 49, 42), (113, 55, 46, 45), (115, 51, 49, 43), (117, 56, 48, 46),
    (121, 55, 51, 46), (123, 58, 51, 48), (129, 57, 56, 49), (131, 61, 55, 51),
    (133, 60, 57, 51), (133, 66, 55, 55), (135, 66, 56, 55), (139, 67, 58, 56),
    (141, 65, 60, 55), (145, 64, 64, 56), (145, 69, 61, 58), (147, 66, 64, 57),
    (153, 70, 66, 60), (153, 72, 65, 61), (157, 78, 66, 66), (159, 78, 67, 66),
    (163, 73, 72, 64), (163, 76, 70, 65), (163, 79, 69, 67), (167, 76, 73, 66),
    (169, 81, 72, 69), (175, 81, 76, 70), (177, 84, 76, 72), (181, 81, 81, 72),
    (183, 83, 81, 73), (183, 91, 78, 78), (185, 91, 79, 78), (187, 88, 81, 76),
    (189, 87, 83, 76), (189, 92, 81, 79), (195, 94, 84, 81), (199, 93, 87, 81) ]

private lemma table1Params_def : table1Params =
    [ (103, 46, 43, 38), (103, 48, 42, 39), (111, 51, 46, 42), (111, 55, 45, 45),
      (113, 49, 49, 42), (113, 55, 46, 45), (115, 51, 49, 43), (117, 56, 48, 46),
      (121, 55, 51, 46), (123, 58, 51, 48), (129, 57, 56, 49), (131, 61, 55, 51),
      (133, 60, 57, 51), (133, 66, 55, 55), (135, 66, 56, 55), (139, 67, 58, 56),
      (141, 65, 60, 55), (145, 64, 64, 56), (145, 69, 61, 58), (147, 66, 64, 57),
      (153, 70, 66, 60), (153, 72, 65, 61), (157, 78, 66, 66), (159, 78, 67, 66),
      (163, 73, 72, 64), (163, 76, 70, 65), (163, 79, 69, 67), (167, 76, 73, 66),
      (169, 81, 72, 69), (175, 81, 76, 70), (177, 84, 76, 72), (181, 81, 81, 72),
      (183, 83, 81, 73), (183, 91, 78, 78), (185, 91, 79, 78), (187, 88, 81, 76),
      (189, 87, 83, 76), (189, 92, 81, 79), (195, 94, 84, 81), (199, 93, 87, 81) ] := by
  rfl

private def table1Pairs : List (ℕ × ℕ) :=
  ((List.range 14).flatMap fun x ↦ (List.range (x + 1)).map fun y ↦ (x, y)).filter fun p ↦
    let v := 1 + p.1 + p.1 ^ 2 + p.2 + p.2 ^ 2
    100 < v && v < 200

private def paramTuple (x y : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (1 + x + x ^ 2 + y + y ^ 2, x * (x + 1) / 2 + y * (y - 1) / 2,
   x * (x - 1) / 2 + y * (y + 1) / 2, x * (x - 1) / 2 + y * (y - 1) / 2)

private lemma dOptimalParamOfPair_eq_tuple (x y : ℕ) :
    Finset.dOptimalParamOfPair x y = paramTuple x y :=
  Finset.dOptimalParamOfPair_def x y

private theorem table1Params_perm_eq :
    ∀ q ∈ table1Params, ∃ p ∈ table1Pairs, Finset.dOptimalParamOfPair p.1 p.2 = q := by
  simp only [dOptimalParamOfPair_eq_tuple]
  decide

private theorem table1Pairs_mem_table1Params :
    ∀ p ∈ table1Pairs, Finset.dOptimalParamOfPair p.1 p.2 ∈ table1Params := by
  simp only [dOptimalParamOfPair_eq_tuple]
  decide

/-- Table 1 has length `40`, has no duplicate parameter sets, and characterizes **every**
normalized D-optimal parameter set `(v; r, s; l)` with `100 < v < 200` (`main.tex:153`). -/
theorem table1Params_length_and_nodup :
    table1Params.length = 40 ∧ table1Params.Nodup :=
  ⟨by decide, by decide⟩

/-- Exact characterization of all normalized D-optimal parameter sets with `100 < v < 200`:
`IsNormalizedDOptimalDFParamSet v r s l ∧ 100 < v ∧ v < 200 ↔ (v, r, s, l) ∈ table1Params`. -/
theorem mem_table1Params_iff (v r s l : ℕ) :
    (Finset.IsNormalizedDOptimalDFParamSet v r s l ∧ 100 < v ∧ v < 200) ↔
      (v, r, s, l) ∈ table1Params := by
  constructor
  · rintro ⟨hnorm, hgt, hlt⟩
    set x := r - l
    set y := s - l
    have hdp : Finset.dOptimalParamOfPair x y = (v, r, s, l) :=
      Finset.dOptimalParamOfPair_pairOfDOptimalParam hnorm
    have hyx : y ≤ x :=
      Nat.sub_le_sub_right (Finset.isNormalizedDOptimalDFParamSet_iff.mp hnorm).2.2 l
    have hv_eq : 1 + x + x ^ 2 + y + y ^ 2 = v := by
      have h1 := congrArg Prod.fst hdp
      simpa only [Finset.dOptimalParamOfPair_def] using h1
    have hx_le : x ≤ 13 := by
      by_contra hx14
      have hx14' : 14 ≤ x := by omega
      have hge : 211 ≤ 1 + x + x ^ 2 := by nlinarith
      omega
    have hp : (x, y) ∈ table1Pairs := by
      simp only [table1Pairs, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨x, Nat.lt_succ_of_le hx_le, y, Nat.lt_succ_of_le hyx, rfl⟩,
        hv_eq.symm ▸ hgt, hv_eq.symm ▸ hlt⟩
    simpa only [hdp] using table1Pairs_mem_table1Params (x, y) hp
  · intro hmem
    rcases table1Params_perm_eq (v, r, s, l) hmem with ⟨p, hp, hdp⟩
    have hyx : p.2 ≤ p.1 := by
      simp only [table1Pairs, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
        Bool.and_eq_true, decide_eq_true_eq] at hp
      rcases hp.1 with ⟨x, _, y, hy, rfl⟩
      exact Nat.lt_succ_iff.mp hy
    have hnorm := Finset.isNormalizedDOptimalDFParamSet_dOptimalParamOfPair hyx
    have hv_bnds : 100 < (Finset.dOptimalParamOfPair p.1 p.2).1 ∧
        (Finset.dOptimalParamOfPair p.1 p.2).1 < 200 := by
      simp only [table1Pairs, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp
      simpa only [Finset.dOptimalParamOfPair_def] using hp.2
    rw [hdp] at hnorm hv_bnds
    exact ⟨hnorm, hv_bnds.1, hv_bnds.2⟩

/-- Helper wrapper proving `IsTwoBlockDifferenceFamily` for `H`-orbit unions
`zmodOrbitUnion H I` and `zmodOrbitUnion H J` using a representative transversal `T`
(`main.tex:159-165, 229-235`). -/
theorem isTwoBlockDF_zmodOrbitUnion {v r s l : ℕ} [NeZero v]
    (H I J T : Finset (ZMod v))
    (hHinv : ∀ h ∈ H, ∃ h' ∈ H, h * h' = 1)
    (hHmul : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ * h₂ ∈ H)
    (hr : (Finset.zmodOrbitUnion H I).card = r)
    (hs : (Finset.zmodOrbitUnion H J).card = s)
    (hcov : ∀ d : ZMod v, d ≠ 0 → ∃ t ∈ T, ∃ h ∈ H, d = h * t ∨ d = -(h * t))
    (ht : ∀ t ∈ T,
      ((Finset.zmodOrbitUnion H I).filter fun x ↦ x - t ∈ Finset.zmodOrbitUnion H I).card +
      ((Finset.zmodOrbitUnion H J).filter fun y ↦ y - t ∈ Finset.zmodOrbitUnion H J).card = l) :
    Finset.IsTwoBlockDifferenceFamily v r s l
      (Finset.zmodOrbitUnion H I) (Finset.zmodOrbitUnion H J) := by
  have hunit : ∀ h ∈ H, IsUnit h := fun h hh ↦ by
    rcases hHinv h hh with ⟨h', _, hh'⟩
    exact ⟨⟨h, h', hh', mul_comm h h' ▸ hh'⟩, rfl⟩
  exact Finset.isTwoBlockDifferenceFamily_zmod_of_reps H
    (Finset.zmodOrbitUnion H I) (Finset.zmodOrbitUnion H J) T hHinv
    (fun h hh ↦ Finset.image_mul_zmodOrbitUnion_eq hHmul hh (hunit h hh))
    (fun h hh ↦ Finset.image_mul_zmodOrbitUnion_eq hHmul hh (hunit h hh))
    hr hs hcov ht

/-- **KKS infinite series** (Koukouvinos–Kounias–Seberry 1991, `main.tex:197-200`): for every prime
power `q`, there exists a cyclic D-optimal difference family in `ZMod (1 + q + q^2)` with parameter
set `(1 + q + q^2; q(q + 1)/2, q(q - 1)/2; q(q - 1)/2)` yielding a D-optimal matrix of order
`2 * (1 + q + q^2)` attaining `ehlichBound (1 + q + q^2)`. -/
theorem exists_isDOptimalMatrix_kks_series {q : ℕ} (hq : IsPrimePow q) :
    ∃ (X Y : Finset (ZMod (1 + q + q ^ 2))),
      Finset.IsTwoBlockDifferenceFamily (1 + q + q ^ 2)
        (q * (q + 1) / 2) (q * (q - 1) / 2) (q * (q - 1) / 2) X Y ∧
      (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix X)
        (Matrix.circulantPmOneMatrix Y)).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet (2 * (1 + q + q ^ 2)) = Matrix.ehlichBound (1 + q + q ^ 2) := by
  have : NeZero (1 + q + q ^ 2) := ⟨by positivity⟩
  obtain ⟨X, Y, hDF⟩ := Finset.exists_isTwoBlockDifferenceFamily_koukouvinos hq
  have hP := (Finset.isNormalizedDOptimalDFParamSet_iff.mp
    (Finset.isNormalizedDOptimalDFParamSet_koukouvinos q)).1
  obtain ⟨hopt, hmax⟩ := isDOptimalMatrix_twoBlockArray_of_paramSet_zmod hP hDF
  exact ⟨X, Y, hDF, hopt, hmax⟩

/-- **Brouwer's symmetric design series** (Brouwer 1983, `main.tex:203-206`): for every odd prime
power `q`, every `h ≥ 1`, and every finite type `V` of cardinality
`1 + 2(q + q^2 + ⋯ + q^h)`, there exists a symmetric `(v, q^h, (q^h - q^(h - 1)) / 2)`-BIBD
on `V`. -/
theorem exists_brouwer_sbibd {V : Type*} [Fintype V] {q h : ℕ}
    (hq : IsPrimePow q) (hodd : Odd q) (hh : 1 ≤ h)
    (hcard : Fintype.card V = Finset.brouwerNumPoints q h) :
    ∃ B : Finset (Finset V),
      B.IsSymmetricBIBD (Finset.brouwerNumPoints q h) (q ^ h) (Finset.brouwerLambda q h) :=
  Finset.exists_isSymmetricBIBD_brouwer hq hodd hh hcard

/-- **Whiteman's SBIBD-to-D-optimal matrix construction** (Whiteman 1990, `main.tex:210-216`),
proved unconditionally under standard Lean axioms: for any `q : ℕ` and any symmetric
`(1 + 2q + 2q^2, q^2, q(q - 1)/2)`-BIBD `B` on `V`, the `{±1}`-incidence matrix
`S = Finset.sbibdPmOneMatrix eV eB` makes `Matrix.whitemanArray S` D-optimal of order
`2 * (1 + 2q + 2q^2)` attaining `ehlichBound (1 + 2q + 2q^2)`. -/
theorem isDOptimalMatrix_whitemanArray_of_sbibd {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSymmetricBIBD (1 + 2 * q + 2 * q ^ 2) (q ^ 2) (q * (q - 1) / 2))
    (eV : Fin (1 + 2 * q + 2 * q ^ 2) ≃ V) (eB : Fin (1 + 2 * q + 2 * q ^ 2) ≃ B) :
    let S := Finset.sbibdPmOneMatrix eV eB
    S.IsPmOneMatrix ∧
      S * Sᵀ = ((1 + 2 * (q : ℤ) + 2 * (q : ℤ) ^ 2) - 1) • 1 +
        Matrix.allOnesSquare (Fin (1 + 2 * q + 2 * q ^ 2)) ℤ ∧
      (Matrix.whitemanArray S).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet (2 * (1 + 2 * q + 2 * q ^ 2)) =
        Matrix.ehlichBound (1 + 2 * q + 2 * q ^ 2) := by
  intro S
  have hq2 : 2 ≤ q := by
    have hpos : 0 < q * (q - 1) / 2 := hB.isBIBD.pos
    rcases q with _ | _ | _
    · simp at hpos
    · simp at hpos
    · omega
  have hS_pm : S.IsPmOneMatrix :=
    Matrix.isPmOneMatrix_iff.mpr (Finset.sbibdPmOneMatrix_entry_eq_one_or_neg_one eV eB)
  have hS_gram : S * Sᵀ = ((1 + 2 * (q : ℤ) + 2 * (q : ℤ) ^ 2) - 1) • 1 +
      Matrix.allOnesSquare (Fin (1 + 2 * q + 2 * q ^ 2)) ℤ := by
    simpa only [← Matrix.allOnesSquare_def] using
      hB.sbibdPmOneMatrix_mul_transpose_whiteman hq2 eV eB
  have hodd_v : Odd (1 + 2 * q + 2 * q ^ 2) := ⟨q + q ^ 2, by ring⟩
  have hcard : Fintype.card (Fin (1 + 2 * q + 2 * q ^ 2)) = 1 + 2 * q + 2 * q ^ 2 :=
    Fintype.card_fin _
  have hgram_cast : S * Sᵀ = (((1 + 2 * q + 2 * q ^ 2 : ℕ) : ℤ) - 1) • 1 +
      Matrix.allOnesSquare (Fin (1 + 2 * q + 2 * q ^ 2)) ℤ := by
    push_cast; exact hS_gram
  exact ⟨hS_pm, hS_gram,
    Matrix.isDOptimalMatrix_whitemanArray hodd_v hcard hS_pm hgram_cast,
    Matrix.maxPmOneDet_two_mul_eq_ehlichBound_of_whitemanArray hodd_v hcard hS_pm hgram_cast⟩

/-- **Whiteman infinite series** (Whiteman 1990 / Brouwer 1983, `main.tex:202-216`): for every odd
prime power `q`, Brouwer's symmetric `(1 + 2q + 2q^2, q^2, q(q - 1)/2)`-BIBD provides a `{±1}`
incidence matrix `S` whose Whiteman array `Matrix.whitemanArray S` is a D-optimal matrix of order
`2 * (1 + 2q + 2q^2)` attaining `ehlichBound (1 + 2q + 2q^2)`. -/
theorem exists_isDOptimalMatrix_whiteman_series {q : ℕ} (hq : IsPrimePow q) (hodd : Odd q) :
    ∃ S : Matrix (Fin (1 + 2 * q + 2 * q ^ 2)) (Fin (1 + 2 * q + 2 * q ^ 2)) ℤ,
      S.IsPmOneMatrix ∧
      S * Sᵀ = ((1 + 2 * (q : ℤ) + 2 * (q : ℤ) ^ 2) - 1) • 1 +
        Matrix.allOnesSquare (Fin (1 + 2 * q + 2 * q ^ 2)) ℤ ∧
      (Matrix.whitemanArray S).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet (2 * (1 + 2 * q + 2 * q ^ 2)) =
        Matrix.ehlichBound (1 + 2 * q + 2 * q ^ 2) := by
  obtain ⟨S, hS_pm, hS_gram⟩ := Finset.exists_whiteman_gram_matrix_of_odd_prime_pow hq hodd
  have hS_pm' : S.IsPmOneMatrix := Matrix.isPmOneMatrix_iff.mpr hS_pm
  have hS_gram' : S * Sᵀ = ((1 + 2 * (q : ℤ) + 2 * (q : ℤ) ^ 2) - 1) • 1 +
      Matrix.allOnesSquare (Fin (1 + 2 * q + 2 * q ^ 2)) ℤ := by
    simpa only [← Matrix.allOnesSquare_def] using hS_gram
  have hodd_v : Odd (1 + 2 * q + 2 * q ^ 2) := ⟨q + q ^ 2, by ring⟩
  have hcard : Fintype.card (Fin (1 + 2 * q + 2 * q ^ 2)) = 1 + 2 * q + 2 * q ^ 2 :=
    Fintype.card_fin _
  have hgram_cast : S * Sᵀ = (((1 + 2 * q + 2 * q ^ 2 : ℕ) : ℤ) - 1) • 1 +
      Matrix.allOnesSquare (Fin (1 + 2 * q + 2 * q ^ 2)) ℤ := by
    push_cast; exact hS_gram'
  exact ⟨S, hS_pm', hS_gram',
    Matrix.isDOptimalMatrix_whitemanArray hodd_v hcard hS_pm' hgram_cast,
    Matrix.maxPmOneDet_two_mul_eq_ehlichBound_of_whitemanArray hodd_v hcard hS_pm' hgram_cast⟩

end Table1AndInfiniteSeries

section FastZModVerification

/-- Kernel-fast evaluation of `Finset.crossDiffCubeSum X Y` in `ZMod v` from a duplicate-free list
`Lx` of elements of `X` in `[0, v)` and a `Nat` bitmask `maskY` of `Y`. -/
def fastZModCrossDiffCubeSum (v : ℕ) (Lx : List ℕ) (maskY : ℕ) : ℕ :=
  (List.range v).foldl
    (fun acc d ↦ acc + (Lx.countP fun a ↦ maskY.testBit ((a + (v - d)) % v)) ^ 3) 0

lemma fastZModCrossDiffCubeSum_def (v : ℕ) (Lx : List ℕ) (maskY : ℕ) :
    fastZModCrossDiffCubeSum v Lx maskY = (List.range v).foldl
      (fun acc d ↦ acc + (Lx.countP fun a ↦ maskY.testBit ((a + (v - d)) % v)) ^ 3) 0 := by
  rfl

private lemma zmod_sub_val_eq {v : ℕ} {a d : ℕ} (hd : d < v) :
    (((a : ZMod v) - (d : ZMod v)).val) = (a + (v - d)) % v := by
  have hsub : (a : ZMod v) - (d : ZMod v) = ((a + (v - d) : ℕ) : ZMod v) := by
    have hvd : (d : ZMod v) + ((v - d : ℕ) : ZMod v) = 0 := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hd.le, ZMod.natCast_self]
    calc
      (a : ZMod v) - (d : ZMod v)
          = (a : ZMod v) - (d : ZMod v) + ((d : ZMod v) + ((v - d : ℕ) : ZMod v)) := by
              rw [hvd, add_zero]
      _ = (a : ZMod v) + ((v - d : ℕ) : ZMod v) := by abel
      _ = ((a + (v - d) : ℕ) : ZMod v) := by rw [Nat.cast_add]
  rw [hsub, ZMod.val_natCast]

/-- Exact card identity rewriting `#(X.filter fun x ↦ x - (d : ZMod v) ∈ Y)` to a `List.countP`
with `Nat.testBit` for fast kernel verification. -/
theorem card_filter_sub_mem_eq_countP {v : ℕ} [NeZero v]
    (X Y : Finset (ZMod v)) (Lx : List ℕ) (maskY : ℕ)
    (hnd : Lx.Nodup) (hlt : ∀ a ∈ Lx, a < v)
    (hX : ∀ i : Fin v, (i.val : ZMod v) ∈ X ↔ i.val ∈ Lx)
    (hY : ∀ j : Fin v, (j.val : ZMod v) ∈ Y ↔ maskY.testBit j.val = true)
    {d : ℕ} (hd : d < v) :
    (X.filter fun x ↦ x - (d : ZMod v) ∈ Y).card =
      Lx.countP fun a ↦ maskY.testBit ((a + (v - d)) % v) := by
  let p : ℕ → Bool := fun a ↦ maskY.testBit ((a + (v - d)) % v)
  have hlen : Lx.countP p = (Lx.filter p).length := List.countP_eq_length_filter
  have hnd' : (Lx.filter p).Nodup := hnd.filter p
  have hcard : (Lx.filter p).length = (Lx.filter p).toFinset.card :=
    (List.toFinset_card_of_nodup hnd').symm
  rw [hlen, hcard]
  symm
  refine Finset.card_bij (fun a _ ↦ (a : ZMod v)) ?_ ?_ ?_
  · intro a ha
    rw [List.mem_toFinset, List.mem_filter] at ha
    have halt : a < v := hlt a ha.1
    have hmemX : (a : ZMod v) ∈ X := (hX ⟨a, halt⟩).mpr ha.1
    have hlt_sub : ((a : ZMod v) - (d : ZMod v)).val < v := ZMod.val_lt _
    have hmemY : (a : ZMod v) - (d : ZMod v) ∈ Y := by
      have h1 := (hY ⟨((a : ZMod v) - (d : ZMod v)).val, hlt_sub⟩).mpr
      dsimp only at h1
      rw [ZMod.natCast_zmod_val, zmod_sub_val_eq hd] at h1
      exact h1 ha.2
    exact Finset.mem_filter.mpr ⟨hmemX, hmemY⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [List.mem_toFinset, List.mem_filter] at ha₁ ha₂
    have h1 := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (hlt a₁ ha₁.1), ZMod.val_natCast_of_lt (hlt a₂ ha₂.1)] at h1
  · intro x hx
    rw [Finset.mem_filter] at hx
    have hxv : x.val < v := ZMod.val_lt x
    have hxLx : x.val ∈ Lx :=
      (hX ⟨x.val, hxv⟩).mp (by simpa only [ZMod.natCast_zmod_val] using hx.1)
    have hxsub : maskY.testBit ((x.val + (v - d)) % v) = true := by
      have hsub := hx.2
      rw [← ZMod.natCast_zmod_val x] at hsub
      have hlt_sub : (((x.val : ZMod v) - (d : ZMod v)).val) < v := ZMod.val_lt _
      have h2 := (hY ⟨((x.val : ZMod v) - (d : ZMod v)).val, hlt_sub⟩).mp
      dsimp only at h2
      rw [ZMod.natCast_zmod_val, zmod_sub_val_eq hd] at h2
      exact h2 hsub
    exact ⟨x.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hxLx, hxsub⟩),
      ZMod.natCast_zmod_val x⟩

private lemma foldl_add_eq_sum_map {α : Type*} (L : List α) (f : α → ℕ) (init : ℕ) :
    L.foldl (fun acc x ↦ acc + f x) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init + f a)]
    omega

/-- Exact identity rewriting `Finset.crossDiffCubeSum X Y` in `ZMod v` to
`fastZModCrossDiffCubeSum v Lx maskY`. -/
theorem crossDiffCubeSum_eq_fastZMod {v : ℕ} [NeZero v]
    (X Y : Finset (ZMod v)) (Lx : List ℕ) (maskY : ℕ)
    (hnd : Lx.Nodup) (hlt : ∀ a ∈ Lx, a < v)
    (hX : ∀ i : Fin v, (i.val : ZMod v) ∈ X ↔ i.val ∈ Lx)
    (hY : ∀ j : Fin v, (j.val : ZMod v) ∈ Y ↔ maskY.testBit j.val = true) :
    Finset.crossDiffCubeSum X Y = fastZModCrossDiffCubeSum v Lx maskY := by
  rw [Finset.crossDiffCubeSum_eq_sum_filter, fastZModCrossDiffCubeSum_def,
    foldl_add_eq_sum_map, zero_add]
  let heqv : ZMod v ≃ Fin v :=
    ⟨fun x ↦ ⟨x.val, ZMod.val_lt x⟩, fun i ↦ (i.val : ZMod v),
     fun x ↦ ZMod.natCast_zmod_val x, fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt)⟩
  rw [Fintype.sum_equiv heqv _
    (fun i : Fin v ↦ (Lx.countP fun a ↦ maskY.testBit ((a + (v - i.val)) % v)) ^ 3)
    fun x ↦ by
      simp only [heqv, Equiv.coe_fn_mk]
      have hcard := card_filter_sub_mem_eq_countP X Y Lx maskY hnd hlt hX hY (ZMod.val_lt x)
      rw [ZMod.natCast_zmod_val] at hcard
      rw [hcard]]
  rw [Fin.sum_univ_eq_sum_range (fun d ↦ (Lx.countP fun a ↦ maskY.testBit ((a + (v - d)) % v)) ^ 3)
    v, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]

/-- Fast bitmask-accelerated version of `isTwoBlockDF_zmodOrbitUnion` for explicit `ZMod v`
orbit-union blocks `X = zmodOrbitUnion H I` and `Y = zmodOrbitUnion H J`. -/
theorem isTwoBlockDF_zmodOrbitUnion_fast {v r s l : ℕ} [NeZero v]
    (H I J T X Y : Finset (ZMod v)) (Lx Ly : List ℕ) (maskX maskY : ℕ)
    (hXeq : Finset.zmodOrbitUnion H I = X) (hYeq : Finset.zmodOrbitUnion H J = Y)
    (hHinv : ∀ h ∈ H, ∃ h' ∈ H, h * h' = 1)
    (hHmul : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ * h₂ ∈ H)
    (hr : X.card = r) (hs : Y.card = s)
    (hcov : ∀ d : ZMod v, d ≠ 0 → ∃ t ∈ T, ∃ h ∈ H, d = h * t ∨ d = -(h * t))
    (hndX : Lx.Nodup) (hltX : ∀ a ∈ Lx, a < v)
    (hmemX : ∀ i : Fin v, (i.val : ZMod v) ∈ X ↔ i.val ∈ Lx)
    (hmaskX : ∀ j : Fin v, (j.val : ZMod v) ∈ X ↔ maskX.testBit j.val = true)
    (hndY : Ly.Nodup) (hltY : ∀ a ∈ Ly, a < v)
    (hmemY : ∀ i : Fin v, (i.val : ZMod v) ∈ Y ↔ i.val ∈ Ly)
    (hmaskY : ∀ j : Fin v, (j.val : ZMod v) ∈ Y ↔ maskY.testBit j.val = true)
    (ht : ∀ t ∈ T,
      (Lx.countP fun a ↦ maskX.testBit ((a + (v - t.val)) % v)) +
      (Ly.countP fun a ↦ maskY.testBit ((a + (v - t.val)) % v)) = l) :
    Finset.IsTwoBlockDifferenceFamily v r s l X Y := by
  subst hXeq hYeq
  refine isTwoBlockDF_zmodOrbitUnion H I J T hHinv hHmul hr hs hcov fun t htT ↦ ?_
  have hcX := card_filter_sub_mem_eq_countP
    (Finset.zmodOrbitUnion H I) (Finset.zmodOrbitUnion H I) Lx maskX
    hndX hltX hmemX hmaskX (ZMod.val_lt t)
  have hcY := card_filter_sub_mem_eq_countP
    (Finset.zmodOrbitUnion H J) (Finset.zmodOrbitUnion H J) Ly maskY
    hndY hltY hmemY hmaskY (ZMod.val_lt t)
  rw [ZMod.natCast_zmod_val] at hcX hcY
  rw [hcX, hcY]
  exact ht t htT

end FastZModVerification

end Papers.arxiv_2210_03931
