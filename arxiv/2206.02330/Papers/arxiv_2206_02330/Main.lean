module

public import Papers.arxiv_2206_02330.General
public import Mathlib.Data.ZMod.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Unrestricted-Length Linear MSRD Codes for Arbitrary Minimum Distances (Corollary 3.1)

This module completes the formalization of Section 3 of Hao Chen, *Linear MSRD Codes with Various
Matrix Sizes and Unrestricted Lengths* (`arXiv:2206.02330v3`), proving Corollary 3.1 together with:
1. the global quadratic-tail condition (`∑ s > i, n s * n s ≤ n i` for every `i` with `i + 1 < t`)
   implying both hypotheses (1) and (2) of Theorem 3.1 at every block index `j` and intra-block
   offset `1 ≤ d₁ ≤ n j`;
2. `corollaryMSRDCode`, `finrank_corollaryMSRDCode`, `card_corollaryMSRDCode`,
   `minSumRankDist_corollaryMSRDCode`, `isMSRD_corollaryMSRDCode`, and `corollary31_msrd_code`
   (formalizing Corollary 3.1 and generalizing it by dropping `StrictAnti n`, while proving
   `antitone_of_quadratic_tail` and `strictAnti_of_quadratic_tail`);
3. `no_code_at_literal_d1_zero`: a compiling counterexample on genuine finite-field matrix carriers
   (`F = ZMod 2`, `t = 2`, `n = ![8, 2]`, `j = 0`, `d₁ = 0`) showing that no `F`-linear code of
   cardinality `|F|^{n_j(n_j - 0 + 1) + ∑_{s > j} n_s^2} = 2^{76}` exists in the `68`-dimensional
   ambient matrix space `M_{8×8}(𝔽₂) × M_{2×2}(𝔽₂)` when `d₁ = 0` is taken literally in Theorem 3.1
   line 77 (documented in `README.md#formalization-notes`);
4. `example_threeBlock_msrd_over_f2`: a concrete non-vacuity witness on three square matrix blocks
   of sizes `25 × 25`, `4 × 4`, and `2 × 2` (`N = 31 > |𝔽₂| + 1 = 3`) over `ZMod 2` constructing
   explicit linear MSRD codes for every minimum sum-rank distance `1 ≤ d ≤ 31`.

## Main declarations

* `Papers.arxiv_2206_02330.antitone_of_quadratic_tail`,
  `Papers.arxiv_2206_02330.strictAnti_of_quadratic_tail`: monotonicity consequences of
  `∀ i : Fin t, i.1 + 1 < t → ∑ s ∈ Finset.Ioi i, n s * n s ≤ n i`.
* `Papers.arxiv_2206_02330.corollaryMSRDCode`: explicit linear MSRD code over any finite field
  `F` for any `1 ≤ d ≤ ∑ i : Fin t, n i` under the quadratic-tail condition.
* `Papers.arxiv_2206_02330.minSumRankDist_corollaryMSRDCode`,
  `Papers.arxiv_2206_02330.isMSRD_corollaryMSRDCode`,
  `Papers.arxiv_2206_02330.corollary31_msrd_code`: Corollary 3.1.
* `Papers.arxiv_2206_02330.no_code_at_literal_d1_zero`: genuine-carrier counterexample for the
  `d₁ = 0` boundary in Theorem 3.1 line 77.
* `Papers.arxiv_2206_02330.example_threeBlock_msrd_over_f2`: concrete three-block MSRD witness
  over `𝔽₂` of total length `N = 31`.

## Source correspondence

* `main.tex`: Section 3, Corollary 3.1 (lines 98--99) and Section 4
  (lines 113--115).

## Formalization Notes

* Theorem 3.1 line 77 writes $0 \le d_1 \le n_j - 1$ in $d_{sr} = \sum_{i=1}^{j-1} n_i + d_1$
  (intended $1 \le d_1 \le n_j$, i.e. $d_1 = \delta + 1$ in Section 1 line 44);
  `no_code_at_literal_d1_zero` disproves existence at $d_1 = 0$ on `F = ZMod 2`, `n = ![8, 2]`.
  Corollary 3.1 itself holds verbatim as stated for every minimum sum-rank distance
  $1 \le d \le \sum_{i < t} n_i$.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2206_02330

section QuadraticTailLemmas

/-- Under the global quadratic-tail condition `∑ s > i, n s * n s ≤ n i` for all `i` with
`i.1 + 1 < t`, every non-last block satisfies `∑ s > j, n s * n s ≤ n j`, and the last block has
empty `Finset.Ioi j`. -/
theorem tail_sq_le_self {t : ℕ} {n : Fin t → ℕ}
    (htail : ∀ i : Fin t, i.1 + 1 < t → ∑ s ∈ Finset.Ioi i, n s * n s ≤ n i) (j : Fin t) :
    ∑ s ∈ Finset.Ioi j, n s * n s ≤ n j := by
  by_cases hj : j.1 + 1 < t
  · exact htail j hj
  · have hemp : Finset.Ioi j = ∅ := by
      ext s
      simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false]
      have hs : s.1 < t := s.2
      omega
    rw [hemp, Finset.sum_empty]
    exact Nat.zero_le _

/-- For every `i < j` and `1 ≤ d₁`, the global quadratic-tail condition at `i` implies hypothesis
(1) of Theorem 3.1: `(n j - d₁ + 1) * n j + ∑ s > j, n s * n s ≤ n i`. -/
theorem pre_sq_le_of_lt {t : ℕ} {n : Fin t → ℕ} [∀ i, NeZero (n i)]
    (htail : ∀ i : Fin t, i.1 + 1 < t → ∑ s ∈ Finset.Ioi i, n s * n s ≤ n i)
    {i j : Fin t} (hij : i < j) {d₁ : ℕ} (hd₁1 : 1 ≤ d₁) :
    (n j - d₁ + 1) * n j + ∑ s ∈ Finset.Ioi j, n s * n s ≤ n i := by
  have hi_lt : i.1 + 1 < t := by
    have hj_lt : j.1 < t := j.2
    have hij_val : i.1 < j.1 := hij
    omega
  have hsub : insert j (Finset.Ioi j) ⊆ Finset.Ioi i := by
    intro s hs
    rw [Finset.mem_Ioi]
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact hij
    · exact lt_trans hij (Finset.mem_Ioi.mp hs')
  have hsum_le := Finset.sum_le_sum_of_subset (f := fun s ↦ n s * n s) hsub
  rw [Finset.sum_insert Finset.notMem_Ioi_self] at hsum_le
  have hnj_pos : 0 < n j := NeZero.pos (n j)
  have hmul_le : (n j - d₁ + 1) * n j ≤ n j * n j :=
    Nat.mul_le_mul_right (n j) (by omega)
  exact (Nat.add_le_add_right hmul_le _).trans (hsum_le.trans (htail i hi_lt))

/-- Positive block sizes satisfying `n_i ≥ ∑_{s > i} n_s^2` for `i < t - 1` are antitone
(`Antitone n`), and strictly decreasing (`StrictAnti n`) whenever every non-initial block has size
`≥ 2` (since `n_j^2 > n_j` for `n_j ≥ 2`). Note that `corollaryMSRDCode` constructs an MSRD code
without requiring `StrictAnti n` at all (so even `n = ![1, 1]` with `1 ≥ 1^2` works). -/
theorem antitone_of_quadratic_tail {t : ℕ} {n : Fin t → ℕ} [∀ i, NeZero (n i)]
    (htail : ∀ i : Fin t, i.1 + 1 < t → ∑ s ∈ Finset.Ioi i, n s * n s ≤ n i) :
    Antitone n := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hi_lt : i.1 + 1 < t := by
      have hj_lt : j.1 < t := j.2
      have hlt_val : i.1 < j.1 := hlt
      omega
    have hj_mem : j ∈ Finset.Ioi i := Finset.mem_Ioi.mpr hlt
    have hsingle : n j * n j ≤ ∑ s ∈ Finset.Ioi i, n s * n s :=
      Finset.single_le_sum (f := fun s ↦ n s * n s) (fun _ _ ↦ Nat.zero_le _) hj_mem
    have hnj_pos : 1 ≤ n j := NeZero.pos (n j)
    have hnj_le_sq : n j ≤ n j * n j := Nat.le_mul_of_pos_right (n j) hnj_pos
    exact hnj_le_sq.trans (hsingle.trans (htail i hi_lt))

/-- If every block after index `0` has size at least `2` (or `t ≤ 1`), the quadratic-tail condition
`n_i ≥ ∑_{s > i} n_s^2` implies `StrictAnti n` (`n_0 > n_1 > ⋯ > n_{t-1}`). -/
theorem strictAnti_of_quadratic_tail {t : ℕ} {n : Fin t → ℕ}
    (hgt1 : ∀ j : Fin t, 0 < j.1 → 2 ≤ n j)
    (htail : ∀ i : Fin t, i.1 + 1 < t → ∑ s ∈ Finset.Ioi i, n s * n s ≤ n i) :
    StrictAnti n := by
  intro i j hij
  have hi_lt : i.1 + 1 < t := by
    have hj_lt : j.1 < t := j.2
    have hij_val : i.1 < j.1 := hij
    omega
  have hj_pos : 0 < j.1 := Nat.lt_of_le_of_lt (Nat.zero_le i.1) hij
  have h2 : 2 ≤ n j := hgt1 j hj_pos
  have hj_mem : j ∈ Finset.Ioi i := Finset.mem_Ioi.mpr hij
  have hsingle : n j * n j ≤ ∑ s ∈ Finset.Ioi i, n s * n s :=
    Finset.single_le_sum (f := fun s ↦ n s * n s) (fun _ _ ↦ Nat.zero_le _) hj_mem
  have hlt_sq : n j < n j * n j := by nlinarith
  exact lt_of_lt_of_le hlt_sq (hsingle.trans (htail i hi_lt))

end QuadraticTailLemmas

section Corollary31

/-- **Explicit linear MSRD code of Corollary 3.1** (`main.tex`, lines 98--99): given positive block
sizes `n : Fin t → ℕ` satisfying the quadratic-tail condition
`∀ i : Fin t, i.1 + 1 < t → ∑ s ∈ Finset.Ioi i, n s * n s ≤ n i` and any target minimum sum-rank
distance `1 ≤ d ≤ ∑ i : Fin t, n i`, decomposes `d = ∑ i < j, n i + δ + 1` (`0 ≤ δ < n j`) via
`SumRankMetric.existsUnique_block_decomp` and constructs `generalMSRDCode` at `d₁ = δ + 1`. -/
noncomputable def corollaryMSRDCode (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)]
    (htail : ∀ i : Fin t, i.1 + 1 < t → ∑ s ∈ Finset.Ioi i, n s * n s ≤ n i)
    {d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ ∑ i : Fin t, n i) :
    Submodule F (∀ i : Fin t, Matrix (Fin (n i)) (Fin (n i)) F) :=
  let p := (SumRankMetric.existsUnique_block_decomp n hd1 hdN).choose
  generalMSRDCode F n p.1 (p.2 + 1)
    (fun _ hij ↦ pre_sq_le_of_lt htail hij (Nat.succ_pos p.2))
    (tail_sq_le_self htail p.1)

/-- `corollaryMSRDCode` is always a nonzero $F$-linear code. -/
theorem corollaryMSRDCode_ne_bot (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)]
    (htail : ∀ i : Fin t, i.1 + 1 < t → ∑ s ∈ Finset.Ioi i, n s * n s ≤ n i)
    {d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ ∑ i : Fin t, n i) :
    corollaryMSRDCode F n htail hd1 hdN ≠ ⊥ := by
  unfold corollaryMSRDCode
  exact generalMSRDCode_ne_bot F n _ (Nat.succ_pos _) _ _

/-- **Corollary 3.1 — Exact minimum sum-rank distance**: for every `1 ≤ d ≤ ∑ i, n i`,
`corollaryMSRDCode F n htail hd1 hdN` has minimum sum-rank distance equal to `d`. -/
theorem minSumRankDist_corollaryMSRDCode (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)]
    (htail : ∀ i : Fin t, i.1 + 1 < t → ∑ s ∈ Finset.Ioi i, n s * n s ≤ n i)
    {d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ ∑ i : Fin t, n i) :
    SumRankMetric.minSumRankDist
      (SetLike.coe (corollaryMSRDCode F n htail hd1 hdN)) = d := by
  unfold corollaryMSRDCode
  set ex := SumRankMetric.existsUnique_block_decomp n hd1 hdN
  have hspec := ex.choose_spec.1
  rcases hspec with ⟨hδ, hd_eq⟩
  rw [minSumRankDist_generalMSRDCode F n ex.choose.1 (Nat.succ_pos _)
    (Nat.succ_le_of_lt hδ) _ _]
  omega

/-- **Corollary 3.1 — MSRD optimality**: for every `1 ≤ d ≤ ∑ i, n i`,
`corollaryMSRDCode F n htail hd1 hdN` is a linear MSRD code (`SumRankMetric.IsMSRD n n`). -/
theorem isMSRD_corollaryMSRDCode (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)]
    (htail : ∀ i : Fin t, i.1 + 1 < t → ∑ s ∈ Finset.Ioi i, n s * n s ≤ n i)
    {d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ ∑ i : Fin t, n i) :
    SumRankMetric.IsMSRD n n (corollaryMSRDCode F n htail hd1 hdN) := by
  unfold corollaryMSRDCode
  set ex := SumRankMetric.existsUnique_block_decomp n hd1 hdN
  have hspec := ex.choose_spec.1
  exact isMSRD_generalMSRDCode F n ex.choose.1 (Nat.succ_pos _)
    (Nat.succ_le_of_lt hspec.1) _ _

/-- **Corollary 3.1 — Exact Singleton dimension**: at the unique decomposition
`d = ∑ i < j, n i + δ + 1` (`0 ≤ δ < n j`), `corollaryMSRDCode` has $F$-dimension
`SumRankMetric.sumRankSingletonDim n n j δ`. -/
theorem finrank_corollaryMSRDCode (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)]
    (htail : ∀ i : Fin t, i.1 + 1 < t → ∑ s ∈ Finset.Ioi i, n s * n s ≤ n i)
    {d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ ∑ i : Fin t, n i)
    {j : Fin t} {δ : ℕ} (hδ : δ < n j) (hd_eq : d = ∑ i ∈ Finset.Iio j, n i + δ + 1) :
    Module.finrank F (corollaryMSRDCode F n htail hd1 hdN) =
      SumRankMetric.sumRankSingletonDim n n j δ := by
  have hmsrd := isMSRD_corollaryMSRDCode F n htail hd1 hdN
  have hdist := minSumRankDist_corollaryMSRDCode F n htail hd1 hdN
  exact hmsrd.2 j δ hδ (hdist.trans hd_eq)

/-- **Corollary 3.1 — Exact Singleton cardinality**: at `d = ∑ i < j, n i + δ + 1` (`0 ≤ δ < n j`),
`Nat.card (corollaryMSRDCode F n htail hd1 hdN) = |F|^{sumRankSingletonDim n n j δ}`. -/
theorem card_corollaryMSRDCode (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)]
    (htail : ∀ i : Fin t, i.1 + 1 < t → ∑ s ∈ Finset.Ioi i, n s * n s ≤ n i)
    {d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ ∑ i : Fin t, n i)
    {j : Fin t} {δ : ℕ} (hδ : δ < n j) (hd_eq : d = ∑ i ∈ Finset.Iio j, n i + δ + 1) :
    Nat.card (corollaryMSRDCode F n htail hd1 hdN) =
      Fintype.card F ^ SumRankMetric.sumRankSingletonDim n n j δ :=
  (isMSRD_corollaryMSRDCode F n htail hd1 hdN).card_eq hδ
    ((minSumRankDist_corollaryMSRDCode F n htail hd1 hdN).trans hd_eq)

/-- **Corollary 3.1 (`main.tex`, lines 98--99)**: let $n_0, n_1, \ldots, n_{t-1}$ be $t$ positive
integers satisfying $n_i \ge \sum_{s > i} n_s^2$ for every $0 \le i < t - 1$ (generalizing
Corollary 3.1 by dropping `StrictAnti n`, which already follows via `strictAnti_of_quadratic_tail`
whenever non-initial blocks have size $\ge 2$). Then for any finite field $F$ and any given minimum
sum-rank distance $1 \le d \le \sum_{i < t} n_i$, the explicit $F$-linear code
`corollaryMSRDCode F n htail hd1 hdN` has minimum sum-rank distance `d` and is MSRD
(`SumRankMetric.IsMSRD n n`), with no restriction on `t` or `∑ i, n i` from `|F|`. -/
theorem corollary31_msrd_code (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (n : Fin t → ℕ) [∀ i, NeZero (n i)]
    (htail : ∀ i : Fin t, i.1 + 1 < t → ∑ s ∈ Finset.Ioi i, n s * n s ≤ n i)
    {d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ ∑ i : Fin t, n i) :
    SumRankMetric.minSumRankDist
      (SetLike.coe (corollaryMSRDCode F n htail hd1 hdN)) = d ∧
      SumRankMetric.IsMSRD n n (corollaryMSRDCode F n htail hd1 hdN) :=
  ⟨minSumRankDist_corollaryMSRDCode F n htail hd1 hdN,
    isMSRD_corollaryMSRDCode F n htail hd1 hdN⟩

end Corollary31

section ErrataAndWitnesses

/-- **Counterexample to literal `d₁ = 0` in Theorem 3.1 (`main.tex`, line 77)**:
over `F = ZMod 2` with `t = 2` blocks of strictly decreasing positive sizes `n = ![8, 2]`
(`8 > 2 > 0`), at `j = 0` and `d₁ = 0`, all standing and local inequalities of Theorem 3.1 hold:
- `0 ≤ d₁ ≤ n 0 - 1` (`0 ≤ 0 ≤ 7`),
- hypothesis 1) is vacuous at `j = 0` (`j = 1` in 1-based indexing), and
- hypothesis 2) holds (`n 0 = 8 ≥ 2^2 = 4 = ∑_{s > 0} n_s^2`),

yet the claimed code cardinality is `2^{8 * (8 - 0 + 1) + 2^2} = 2^{76}`, which exceeds the
cardinality `2^{8^2 + 2^2} = 2^{68}` of the entire ambient matrix space
`M_{8×8}(𝔽₂) × M_{2×2}(𝔽₂)`. Hence no subset (and a fortiori no `𝔽₂`-linear code) of that
cardinality exists. Compare Section 1 line 44 (`d_{sr} = ∑_{i < j} n_i + δ + 1` with
`0 ≤ δ ≤ n_j - 1`, i.e. `d₁ = δ + 1 ∈ {1, ..., n_j}`). -/
theorem no_code_at_literal_d1_zero :
    let n : Fin 2 → ℕ := ![8, 2]
    StrictAnti n ∧
      (∀ i : Fin 2, 0 < n i) ∧
      ∑ s ∈ Finset.Ioi (0 : Fin 2), n s * n s ≤ n 0 ∧
      ¬ ∃ C : Submodule (ZMod 2)
          (∀ i : Fin 2, Matrix (Fin (n i)) (Fin (n i)) (ZMod 2)),
        Nat.card C =
          Fintype.card (ZMod 2) ^
            ((n 0 - 0 + 1) * n 0 + ∑ s ∈ Finset.Ioi (0 : Fin 2), n s * n s) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i
    fin_cases i <;> decide
  · have hIoi : Finset.Ioi (0 : Fin 2) = {1} := by ext i; fin_cases i <;> simp
    rw [hIoi, Finset.sum_singleton]
    decide
  · rintro ⟨C, hcard⟩
    have hIoi : Finset.Ioi (0 : Fin 2) = {1} := by ext i; fin_cases i <;> simp
    rw [hIoi, Finset.sum_singleton] at hcard
    have hle_dim : Module.finrank (ZMod 2) C ≤
        Module.finrank (ZMod 2)
          (∀ i : Fin 2, Matrix (Fin (![8, 2] i)) (Fin (![8, 2] i)) (ZMod 2)) :=
      Submodule.finrank_le C
    rw [Module.finrank_pi_fintype, Fin.sum_univ_two, Module.finrank_matrix, Module.finrank_matrix,
      Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one, mul_one] at hle_dim
    have hcard_C : Nat.card C = 2 ^ Module.finrank (ZMod 2) C := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]
    rw [hcard_C, ZMod.card] at hcard
    have hexp_eq : Module.finrank (ZMod 2) C = 76 :=
      Nat.pow_right_injective (by decide : 1 < 2) hcard
    have hdim_amb : (![8, 2] (0 : Fin 2)) * (![8, 2] (0 : Fin 2)) +
        (![8, 2] (1 : Fin 2)) * (![8, 2] (1 : Fin 2)) = 68 := by decide
    omega

/-- Three-block dimension profile `![25, 4, 2]` with total matrix size `N = 25 + 4 + 2 = 31`. -/
@[expose] def threeBlockProfile : Fin 3 → ℕ := ![25, 4, 2]

local instance instNeZeroThreeBlockProfile (i : Fin 3) : NeZero (threeBlockProfile i) :=
  ⟨by fin_cases i <;> decide⟩

/-- **Concrete intended-domain non-vacuity witness**: over the binary field `ZMod 2` (`q = 2`,
where classical Hamming MDS codes have length bounded by `q + 1 = 3` except trivial cases), the
three-block profile `n = ![25, 4, 2]` (`25 > 4 > 2 > 0`, `25 ≥ 4^2 + 2^2 = 20`, `4 ≥ 2^2 = 4`,
total length `N = 31`) satisfies all hypotheses of Theorem 3.1 and Corollary 3.1, yielding an
explicit `𝔽₂`-linear MSRD code of minimum sum-rank distance `d` for every `1 ≤ d ≤ 31`. -/
theorem example_threeBlock_msrd_over_f2 :
    StrictAnti threeBlockProfile ∧
      (∑ i : Fin 3, threeBlockProfile i = 31) ∧
      (∀ d : ℕ, (hd1 : 1 ≤ d) → (hdN : d ≤ 31) →
        ∃ C : Submodule (ZMod 2)
            (∀ i : Fin 3,
              Matrix (Fin (threeBlockProfile i)) (Fin (threeBlockProfile i)) (ZMod 2)),
          SumRankMetric.minSumRankDist (SetLike.coe C) = d ∧
            SumRankMetric.IsMSRD threeBlockProfile threeBlockProfile C) := by
  have hstrict : StrictAnti threeBlockProfile := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [threeBlockProfile] at hij ⊢
  have hsum : ∑ i : Fin 3, threeBlockProfile i = 31 := by
    decide
  have htail : ∀ i : Fin 3, i.1 + 1 < 3 →
      ∑ s ∈ Finset.Ioi i, threeBlockProfile s * threeBlockProfile s ≤ threeBlockProfile i := by
    decide
  refine ⟨hstrict, hsum, fun d hd1 hdN ↦ ?_⟩
  have hdN' : d ≤ ∑ i : Fin 3, threeBlockProfile i := by omega
  refine ⟨corollaryMSRDCode (ZMod 2) threeBlockProfile htail hd1 hdN',
    minSumRankDist_corollaryMSRDCode (ZMod 2) threeBlockProfile htail hd1 hdN',
    isMSRD_corollaryMSRDCode (ZMod 2) threeBlockProfile htail hd1 hdN'⟩

end ErrataAndWitnesses

end Papers.arxiv_2206_02330

end
