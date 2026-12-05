module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Alberto Ravagnani, "Rook
   Theory of the Etzion-Silberstein Conjecture", arXiv:2209.05114,
   https://arxiv.org/abs/2209.05114, DOI: https://doi.org/10.5802/alco.337. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.QRook
public import PaperLib.Combinatorics.Enumerative.HaglundRank
public import PaperLib.InformationTheory.Coding.FerrersRank
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2209_05114.Basic
public import Papers.arxiv_2209_05114.MDSConstructible

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Papers.arxiv_2209_05114.BallDegrees

/-!
# Combinatorial Subspace-Counting Existence Bounds and Benchmark Diagrams

This module formalizes the combinatorial subspace-counting lower bound on $k$-dimensional Ferrers
rank-metric spaces, the $5 \times 6$ benchmark diagram `[2, 3, 3, 3, 4, 5]`, and all five
parameter rows of the existence benchmark table from Section 4 of Gruica and Ravagnani's paper on
the rook theory of the Etzion–Silberstein conjecture (`arXiv:2209.05114`):

1. **Combinatorial existence lower bound (`existenceLowerBound`,
   `existenceLowerBound_le_card_isFerrersRankSpace`,
   `exists_isFerrersRankSpace_of_existenceLowerBound_pos`,
   `etzionSilbersteinConjectureAt_of_existenceLowerBound_pos`)**: double-counting $k$-dimensional
   subspaces of `B.supportedMatrices F` avoiding nonzero matrices in `ferrersBall F B (d - 1)`
   yields at least $\binom{|B|}{k}_q - \frac{B_q(B, d - 1) - 1}{q - 1}\binom{|B| - 1}{k - 1}_q$
   many $k$-dimensional `[B, d]`-spaces over $\mathbb{F}_q$.
2. **Detailed $5 \times 6$ benchmark (`exampleExistBoard = [2, 3, 3, 3, 4, 5]`)**: verification of
   MDS-constructibility at `d = 4` (`κ = 3`), positivity of the existence lower bound over
   $\mathbb{F}_3$ (`345241120940998775695104 > 0`) establishing `EtzionSilbersteinConjectureAt
   (ZMod 3) exampleExistBoard 4`, and negativity of the lower bound over $\mathbb{F}_2$.
3. **All five parameter rows of the existence benchmark table
   (`tableRow1Board`..`tableRow5Board`)**: verification of properness,
   `etzionSilbersteinBound = κ`, MDS-constructibility, exact Haglund ball evaluation
   $B_q(\mathcal{F}, d - 1)$, strict scientific-notation lower bounds (`> 105 * 10 ^ 31`,
   `> 178 * 10 ^ 126`, `> 291 * 10 ^ 22`, `> 110 * 10 ^ 77`, `> 619 * 10 ^ 116`), and
   `EtzionSilbersteinConjectureAt` over $\mathbb{F}_3$, $\mathbb{F}_2$, $\mathbb{F}_4$, and
   $\mathbb{F}_5$.

## Main declarations

- `existenceLowerBound`, `existenceLowerBound_le_card_isFerrersRankSpace`,
  `exists_isFerrersRankSpace_of_existenceLowerBound_pos`,
  `etzionSilbersteinConjectureAt_of_existenceLowerBound_pos`.
- `exampleExistBoard`, `isMDSConstructible_exampleExistBoard_four`,
  `existenceLowerBound_three_exampleExistBoard`,
  `etzionSilbersteinConjectureAt_zmod_three_exampleExistBoard_four`,
  `existenceLowerBound_two_exampleExistBoard`.
- `tableRow1Board`, `lt_existenceLowerBound_tableRow1Board`,
  `etzionSilbersteinConjectureAt_zmod_three_tableRow1Board_five`.
- `tableRow2Board`, `lt_existenceLowerBound_tableRow2Board`,
  `etzionSilbersteinConjectureAt_zmod_three_tableRow2Board_three`.
- `tableRow3Board`, `lt_existenceLowerBound_tableRow3Board`,
  `etzionSilbersteinConjectureAt_zmod_two_tableRow3Board_six`.
- `tableRow4Board`, `lt_existenceLowerBound_tableRow4Board`,
  `etzionSilbersteinConjectureAt_galoisField_four_tableRow4Board_seven`.
- `tableRow5Board`, `lt_existenceLowerBound_tableRow5Board`,
  `etzionSilbersteinConjectureAt_zmod_five_tableRow5Board_eight`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (`\label{sec:4}`):

- `\label{prop:existlb}` (`main.tex:1273–1294`): `existenceLowerBound`,
  `existenceLowerBound_le_card_isFerrersRankSpace`,
  `exists_isFerrersRankSpace_of_existenceLowerBound_pos`,
  `etzionSilbersteinConjectureAt_of_existenceLowerBound_pos`.
- `\label{ex:easyexist}` (`main.tex:1301–1352`, `\label{F-233345}`): `exampleExistBoard`,
  `isMDSConstructible_exampleExistBoard_four`, `eval_three_haglundBallPoly_exampleExistBoard_three`,
  `existenceLowerBound_three_exampleExistBoard`,
  `etzionSilbersteinConjectureAt_zmod_three_exampleExistBoard_four`,
  `existenceLowerBound_two_exampleExistBoard`.
- `\label{table_exist}` (`main.tex:1369–1379`): `tableRow1Board`..`tableRow5Board` and their
  ball evaluations, existence lower bounds, and `EtzionSilbersteinConjectureAt` theorems.
-/

public section

namespace Papers.arxiv_2209_05114

open Combinatorics RankMetric
open scoped Polynomial

/-! ### Combinatorial subspace-counting existence lower bound -/

/-- The **combinatorial existence lower bound** for the number of $k$-dimensional `[B, d]`-spaces
over $\mathbb{F}_q$:
$\binom{|B|}{k}_q - \frac{B_q(B, d - 1) - 1}{q - 1} \binom{|B| - 1}{k - 1}_q \in \mathbb{Z}$. -/
noncomputable def existenceLowerBound (q : ℕ) {n m : ℕ} (B : FerrersBoard n m) (k d : ℕ) : ℤ :=
  ((qBinom q B.cells.card k : ℕ) : ℤ) -
    (((haglundBallPoly B (d - 1)).eval (q : ℤ) - 1) / ((q : ℤ) - 1)) *
      ((qBinom q (B.cells.card - 1) (k - 1) : ℕ) : ℤ)

/-- Definitional unfolding of `existenceLowerBound`. -/
theorem existenceLowerBound_def (q : ℕ) {n m : ℕ} (B : FerrersBoard n m) (k d : ℕ) :
    existenceLowerBound q B k d =
      ((qBinom q B.cells.card k : ℕ) : ℤ) -
        (((haglundBallPoly B (d - 1)).eval (q : ℤ) - 1) / ((q : ℤ) - 1)) *
          ((qBinom q (B.cells.card - 1) (k - 1) : ℕ) : ℤ) := by rfl

/-- **Combinatorial Lower Bound on $k$-Dimensional `[B, d]`-Spaces**: over any finite field `F`,
for every Ferrers board `B`, `1 ≤ k`, and `1 ≤ d`, there are at least
`existenceLowerBound (Fintype.card F) B k d` subspaces `C ≤ M_{n × m}(F)` that are $k$-dimensional
`[B, d]`-spaces. -/
theorem existenceLowerBound_le_card_isFerrersRankSpace (F : Type*) [Field F] [Fintype F]
    {n m k d : ℕ} (B : FerrersBoard n m) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    existenceLowerBound (Fintype.card F) B k d ≤
      (Nat.card { C : Submodule F (Matrix (Fin n) (Fin m) F) //
        IsFerrersRankSpace F B d C ∧ Module.finrank F C = k } : ℤ) := by
  classical
  let V := B.supportedMatrices F
  have : Fintype V := Fintype.ofFinite V
  have : Fintype (Submodule F V) := Fintype.ofFinite (Submodule F V)
  let allK : Finset (Submodule F V) :=
    Finset.univ.filter fun U : Submodule F V ↦ Module.finrank F U = k
  let goodK : Finset (Submodule F V) := Finset.univ.filter fun U : Submodule F V ↦
    Module.finrank F U = k ∧ ∀ M ∈ U, M ≠ 0 → d ≤ M.1.rank
  let Lset : Finset (Submodule F V) := Finset.univ.filter fun L : Submodule F V ↦
    Module.finrank F L = 1 ∧ (L : Set V) ⊆ ferrersBall F B (d - 1)
  let badK : Finset (Submodule F V) :=
    Lset.biUnion fun L ↦ Finset.univ.filter fun U : Submodule F V ↦ L ≤ U ∧ Module.finrank F U = k
  have hgood_card :
      Nat.card { C : Submodule F (Matrix (Fin n) (Fin m) F) //
        IsFerrersRankSpace F B d C ∧ Module.finrank F C = k } = goodK.card := by
    rw [← Fintype.card_coe goodK, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun C ↦ ⟨C.1.comap V.subtype, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
        invFun := fun U ↦ ⟨U.1.map V.subtype, ?_, ?_⟩
        left_inv := fun C ↦ Subtype.ext <| by
          dsimp only
          rw [Submodule.map_comap_subtype, inf_eq_right.mpr (isFerrersRankSpace_iff.mp C.2.1).1]
        right_inv := fun U ↦ Subtype.ext <|
          Submodule.comap_map_eq_of_injective V.injective_subtype U.1 }
    · exact (Submodule.comapSubtypeEquivOfLe (isFerrersRankSpace_iff.mp C.2.1).1).finrank_eq.trans
        C.2.2
    · exact fun M hM hM0 ↦ (isFerrersRankSpace_iff.mp C.2.1).2 M.1 hM fun h0 ↦ hM0 (Subtype.ext h0)
    · rw [isFerrersRankSpace_iff]
      refine ⟨Submodule.map_subtype_le V U.1, fun N hN hN0 ↦ ?_⟩
      obtain ⟨M, hMU, rfl⟩ := Submodule.mem_map.mp hN
      exact (Finset.mem_filter.mp U.2).2.2 M hMU fun h0 ↦ hN0 (by simp [h0])
    · exact (Submodule.equivMapOfInjective V.subtype V.injective_subtype U.1).symm.finrank_eq.trans
        (Finset.mem_filter.mp U.2).2.1
  have hall_card : allK.card = qBinom (Fintype.card F) B.cells.card k := by
    dsimp only [allK]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Submodule.natCard_finrank_eq,
      Nat.card_eq_fintype_card, B.finrank_supportedMatrices F]
  have hpart_all : allK \ badK = goodK := by
    ext U
    simp only [allK, badK, goodK, Lset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion, not_exists, not_and]
    refine ⟨fun ⟨hUk, hno⟩ ↦ ⟨hUk, fun M hMU hM0 ↦ ?_⟩, fun ⟨hUk, hgood⟩ ↦ ⟨hUk, ?_⟩⟩
    · by_contra hlt
      have hMr : M ∈ ferrersBall F B (d - 1) := by rw [mem_ferrersBall_iff_rank_le]; omega
      have hspan_sub : ((F ∙ M : Submodule F V) : Set V) ⊆ ferrersBall F B (d - 1) :=
        fun N hN ↦ by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hN
          exact smul_mem_ferrersBall c hMr
      exact hno (F ∙ M) ⟨finrank_span_singleton hM0, hspan_sub⟩
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hMU)) hUk
    · intro L ⟨hL1, hLball⟩ hLU _
      obtain ⟨M, hML, hM0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := L)
        (fun hbot ↦ by rw [hbot, finrank_bot] at hL1; omega)
      have hMr := mem_ferrersBall_iff_rank_le.mp (hLball hML)
      have hge := hgood M (hLU hML) hM0; omega
  have hbad_sub : badK ⊆ allK := fun U hU ↦ by
    obtain ⟨L, _, hLU⟩ := Finset.mem_biUnion.mp hU
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hLU).2.2⟩
  have hbad_le : badK.card ≤ Lset.card * qBinom (Fintype.card F) (B.cells.card - 1) (k - 1) := by
    refine Finset.card_biUnion_le.trans ?_
    have hterm : ∀ L ∈ Lset,
        (Finset.univ.filter fun U : Submodule F V ↦ L ≤ U ∧ Module.finrank F U = k).card =
          qBinom (Fintype.card F) (B.cells.card - 1) (k - 1) := fun L hL ↦ by
      have hL1 : Module.finrank F L = 1 := (Finset.mem_filter.mp hL).2.1
      have hfilt_eq :
          (Finset.univ.filter fun U : Submodule F V ↦ L ≤ U ∧ Module.finrank F U = k) =
            Finset.univ.filter fun U : Submodule F V ↦
              L ≤ U ∧ U ≤ (⊤ : Submodule F V) ∧
                Module.finrank F U = Module.finrank F L + (k - 1) := by
        ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_top, hL1]
        rw [(by omega : 1 + (k - 1) = k)]
      rw [hfilt_eq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        Submodule.natCard_le_and_le_and_finrank_eq (le_top : L ≤ ⊤) (k - 1),
        Nat.card_eq_fintype_card, finrank_top, B.finrank_supportedMatrices F, hL1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hdiv_eq :
      (((haglundBallPoly B (d - 1)).eval (Fintype.card F : ℤ) - 1) /
        ((Fintype.card F : ℤ) - 1)) = (Lset.card : ℤ) := by
    have hmul := card_lines_in_ferrersBall_mul_sub_one F B (d - 1)
    have hL_nat : Nat.card { L : Submodule F V //
        Module.finrank F L = 1 ∧ (L : Set V) ⊆ ferrersBall F B (d - 1) } =
        Lset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hq1 : (Fintype.card F : ℤ) - 1 ≠ 0 := by
      have hgt : 1 < Fintype.card F := Fintype.one_lt_card; omega
    rw [hL_nat] at hmul; rw [← hmul, Int.mul_ediv_cancel _ hq1]
  have hsdiff : goodK.card + badK.card = allK.card := by
    rw [← hpart_all]; exact Finset.card_sdiff_add_card_eq_card hbad_sub
  rw [existenceLowerBound_def, hdiv_eq, hgood_card]
  have hbad_z : (badK.card : ℤ) ≤
      (Lset.card : ℤ) * ((qBinom (Fintype.card F) (B.cells.card - 1) (k - 1) : ℕ) : ℤ) := by
    exact_mod_cast hbad_le
  have hall_z : (goodK.card : ℤ) + (badK.card : ℤ) =
      ((qBinom (Fintype.card F) B.cells.card k : ℕ) : ℤ) := by
    rw [← hall_card]; exact_mod_cast hsdiff
  linarith

/-- If `0 < existenceLowerBound (Fintype.card F) B k d` for `1 ≤ k` and `1 ≤ d`, then there exists
a $k$-dimensional `[B, d]`-space over `F`. -/
theorem exists_isFerrersRankSpace_of_existenceLowerBound_pos (F : Type*) [Field F] [Fintype F]
    {n m k d : ℕ} (B : FerrersBoard n m) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hpos : 0 < existenceLowerBound (Fintype.card F) B k d) :
    ∃ C : Submodule F (Matrix (Fin n) (Fin m) F),
      IsFerrersRankSpace F B d C ∧ Module.finrank F C = k := by
  have hle := existenceLowerBound_le_card_isFerrersRankSpace F B hk hd
  have hcard_pos : 0 < Nat.card { C : Submodule F (Matrix (Fin n) (Fin m) F) //
      IsFerrersRankSpace F B d C ∧ Module.finrank F C = k } := by omega
  obtain ⟨⟨C, hC⟩⟩ := Nat.card_pos_iff.mp hcard_pos
  exact ⟨C, hC⟩

/-- At `k = B.etzionSilbersteinBound d`, positivity of
`existenceLowerBound (Fintype.card F) B (B.etzionSilbersteinBound d) d` for `1 ≤ d` establishes
`EtzionSilbersteinConjectureAt F B d`. -/
theorem etzionSilbersteinConjectureAt_of_existenceLowerBound_pos (F : Type*) [Field F] [Fintype F]
    {n m d : ℕ} (B : FerrersBoard n m) (hd : 1 ≤ d)
    (hpos : 0 < existenceLowerBound (Fintype.card F) B (B.etzionSilbersteinBound d) d) :
    EtzionSilbersteinConjectureAt F B d := by
  rcases Nat.eq_zero_or_pos (B.etzionSilbersteinBound d) with h0 | hk_pos
  · exact etzionSilbersteinConjectureAt_of_etzionSilbersteinBound_eq_zero F h0
  · obtain ⟨C, hC, hdim⟩ := exists_isFerrersRankSpace_of_existenceLowerBound_pos F B hk_pos hd hpos
    exact ⟨C, hC, hdim⟩

/-! ### General evaluation engines for `qBinom` and `haglundBallPoly` -/

private theorem qBinom_mul_prod_pow_sub_one (q n k : ℕ) :
    qBinom q n k * ∏ i ∈ Finset.range k, (q ^ (i + 1) - 1) =
      ∏ i ∈ Finset.range k, (q ^ (n - i) - 1) := by
  induction k with
  | zero => rw [Finset.prod_range_zero, Finset.prod_range_zero, qBinom_zero_right, mul_one]
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc qBinom q n (k + 1) * ((∏ i ∈ Finset.range k, (q ^ (i + 1) - 1)) * (q ^ (k + 1) - 1))
        = (qBinom q n (k + 1) * (q ^ (k + 1) - 1)) *
            ∏ i ∈ Finset.range k, (q ^ (i + 1) - 1) := by ring
      _ = (qBinom q n k * (q ^ (n - k) - 1)) *
            ∏ i ∈ Finset.range k, (q ^ (i + 1) - 1) := by rw [qBinom_mul_pow_sub_one]
      _ = (qBinom q n k * ∏ i ∈ Finset.range k, (q ^ (i + 1) - 1)) * (q ^ (n - k) - 1) := by ring
      _ = (∏ i ∈ Finset.range k, (q ^ (n - i) - 1)) * (q ^ (n - k) - 1) := by rw [ih]

private theorem qBinom_eq_of_prod (q n k v : ℕ)
    (hd : 0 < ∏ i ∈ Finset.range k, (q ^ (i + 1) - 1))
    (h : ∏ i ∈ Finset.range k, (q ^ (n - i) - 1) = v * ∏ i ∈ Finset.range k, (q ^ (i + 1) - 1)) :
    qBinom q n k = v :=
  Nat.eq_of_mul_eq_mul_right hd ((qBinom_mul_prod_pow_sub_one q n k).trans h)

private def haglundStepPairs (q : ℤ) (c : ℕ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | _, [_] => []
  | j, p₀ :: p₁ :: rest =>
    (if j ≤ c then q ^ (j + 1) * p₁ + (q ^ c - q ^ j) * p₀ else 0) ::
      haglundStepPairs q c (j + 1) (p₁ :: rest)

private def haglundStepList (q : ℤ) (prev : List ℤ) (c : ℕ) : List ℤ :=
  1 :: haglundStepPairs q c 0 prev

private def haglundBallEval (cols : List ℕ) (r : ℕ) (q : ℤ) : ℤ :=
  (cols.foldl (haglundStepList q) (1 :: List.replicate r 0)).sum

private theorem haglundStepPairs_map_range' (q : ℤ) (c : ℕ) (f : ℕ → ℤ) :
    ∀ s j,
      haglundStepPairs q c j ((List.range' j (s + 1)).map f) =
        (List.range' j s).map fun k ↦
          if k ≤ c then q ^ (k + 1) * f (k + 1) + (q ^ c - q ^ k) * f k else 0
  | 0, _ => rfl
  | s + 1, j => congrArg (_ :: ·) (haglundStepPairs_map_range' q c f s (j + 1))

private theorem map_range'_succ_eq (g : ℕ → ℤ) :
    ∀ s j, (List.range' j s).map (fun k ↦ g (k + 1)) = (List.range' (j + 1) s).map g
  | 0, _ => rfl
  | s + 1, j => congrArg (g (j + 1) :: ·) (map_range'_succ_eq g s (j + 1))

private theorem map_range'_col_zero {n : ℕ} (B : FerrersBoard n 0) (q : ℤ) :
    ∀ s j, (List.range' (j + 1) s).map (fun k ↦ (haglundRankPoly B k).eval q) = List.replicate s 0
  | 0, _ => rfl
  | s + 1, j => by
    simp only [List.range'_succ, List.map_cons, haglundRankPoly_col_zero_succ,
      Polynomial.eval_zero, List.replicate_succ]
    exact congrArg (0 :: ·) (map_range'_col_zero B q s (j + 1))

private theorem ofFn_succ_snoc {α : Type*} :
    ∀ {m : ℕ} (g : Fin (m + 1) → α),
      List.ofFn g = List.ofFn (fun i : Fin m ↦ g i.castSucc) ++ [g (Fin.last m)]
  | 0, g => rfl
  | m + 1, g => by
    rw [List.ofFn_succ (f := g), List.ofFn_succ (f := fun i : Fin (m + 1) ↦ g i.castSucc),
      List.cons_append]
    exact congrArg (g 0 :: ·) (ofFn_succ_snoc (fun i : Fin (m + 1) ↦ g i.succ))

private theorem foldl_haglundStepList_colHeight {n m : ℕ} (B : FerrersBoard n m) (r : ℕ) (q : ℤ) :
    (List.ofFn B.colHeight).foldl (haglundStepList q) (1 :: List.replicate r 0) =
      (List.range' 0 (r + 1)).map fun k ↦ (haglundRankPoly B k).eval q := by
  induction m with
  | zero =>
    have hnil : List.ofFn B.colHeight = [] := by simp
    rw [hnil, List.foldl_nil, List.range'_succ, List.map_cons, haglundRankPoly_zero,
      Polynomial.eval_one, map_range'_col_zero B q r 0]
  | succ m ih =>
    have hsnoc : List.ofFn B.colHeight =
        List.ofFn B.dropLastCol.colHeight ++ [B.colHeight (Fin.last m)] := by
      rw [ofFn_succ_snoc]
      congr 1
      exact congrArg List.ofFn (funext fun i ↦ (FerrersBoard.colHeight_dropLastCol B i).symm)
    rw [hsnoc, List.foldl_append, List.foldl_cons, List.foldl_nil, ih B.dropLastCol]
    unfold haglundStepList
    rw [haglundStepPairs_map_range', List.range'_succ, List.map_cons, haglundRankPoly_zero,
      Polynomial.eval_one, ← map_range'_succ_eq (fun k ↦ (haglundRankPoly B k).eval q) r 0]
    congr 1; apply List.map_congr_left
    intro k _
    set c := B.colHeight (Fin.last m)
    by_cases hkc : k ≤ c
    · simp only [hkc, ↓reduceIte]
      rw [haglundRankPoly_succ_col_of_le B hkc]; simp [c]
    · simp only [hkc, ↓reduceIte]
      rw [haglundRankPoly_succ_col_of_lt B (Nat.lt_of_not_ge hkc), Polynomial.eval_zero]

private theorem sum_map_range'_zero (f : ℕ → ℤ) :
    ∀ s, ((List.range' 0 s).map f).sum = ∑ k ∈ Finset.range s, f k
  | 0 => rfl
  | s + 1 => by
    rw [← List.range_eq_range', List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, List.range_eq_range', sum_map_range'_zero f s,
      Finset.sum_range_succ]

private theorem eval_haglundBallPoly_ofColHeights {n m : ℕ} (c : Fin m → ℕ) (hc_mono : Monotone c)
    (hc_le : ∀ j, c j ≤ n) (r : ℕ) (q : ℤ) :
    (haglundBallPoly (FerrersBoard.ofColHeights c hc_mono hc_le) r).eval q =
      haglundBallEval (List.ofFn c) r q := by
  let B := FerrersBoard.ofColHeights c hc_mono hc_le
  have hcol : List.ofFn c = List.ofFn B.colHeight :=
    congrArg List.ofFn (funext fun j ↦ (FerrersBoard.colHeight_ofColHeights c hc_mono hc_le j).symm)
  rw [haglundBallEval, hcol, foldl_haglundStepList_colHeight, sum_map_range'_zero,
    haglundBallPoly_def, ← Polynomial.coe_evalRingHom, map_sum]

private theorem etzionSilbersteinBound_ofColHeights_eq {n m d : ℕ} (c : Fin m → ℕ)
    (hc_mono : Monotone c) (hc_le : ∀ j, c j ≤ n) (hd : 1 ≤ d) :
    (FerrersBoard.ofColHeights c hc_mono hc_le).etzionSilbersteinBound d =
      (Finset.range d).inf' ⟨0, Finset.mem_range.mpr hd⟩ fun j ↦
        ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t.1 + d < m + 1 + j), (c t - j) := by
  rw [FerrersBoard.etzionSilbersteinBound_eq_inf' _ hd]
  refine Finset.inf'_congr ⟨0, Finset.mem_range.mpr hd⟩ rfl fun j _ ↦ ?_
  rw [FerrersBoard.kappaAt_def]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [FerrersBoard.colHeight_ofColHeights]

private theorem diagCard_ofColHeights_eq {n m i : ℕ} (c : Fin m → ℕ)
    (hc_mono : Monotone c) (hc_le : ∀ j, c j ≤ n) :
    diagCard (FerrersBoard.ofColHeights c hc_mono hc_le) i =
      (Finset.univ.filter fun b : Fin m ↦ m ≤ b.1 + i ∧ b.1 + i - m < c b).card := by
  let B := FerrersBoard.ofColHeights c hc_mono hc_le
  rw [diagCard_def]
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    rcases mem_diagCells.mp hp with ⟨hpD, hpB⟩
    have heq := mem_boardDiag.mp hpD
    have hlt := (FerrersBoard.mem_ofColHeights c hc_mono hc_le (a, b)).mp hpB
    dsimp only at heq hlt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hna := isNonAttacking_boardDiag n m i
    by_contra hne
    exact (hna p₁ (mem_diagCells.mp hp₁).1 p₂ (mem_diagCells.mp hp₂).1 hne).2 heq
  · intro b hb
    rcases (Finset.mem_filter.mp hb).2 with ⟨hge, hlt⟩
    have ha_lt : b.1 + i - m < n := lt_of_lt_of_le hlt (hc_le b)
    refine ⟨(⟨b.1 + i - m, ha_lt⟩, b), mem_diagCells.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [mem_boardDiag]; dsimp only; omega
    · rw [FerrersBoard.mem_ofColHeights]; exact hlt

/-! ### Detailed $5 \times 6$ benchmark $\mathcal{F} = [2, 3, 3, 3, 4, 5]$ -/

/-- The $5 \times 6$ proper Ferrers diagram `[2, 3, 3, 3, 4, 5]` on which the combinatorial
existence bound establishes an optimal `[B, 4]`-space of dimension `3` over $\mathbb{F}_3$. -/
def exampleExistBoard : FerrersBoard 5 6 :=
  FerrersBoard.ofColHeights ![2, 3, 3, 3, 4, 5] (by decide) (by decide)

/-- Definitional unfolding of `exampleExistBoard`. -/
theorem exampleExistBoard_def :
    exampleExistBoard =
      FerrersBoard.ofColHeights ![2, 3, 3, 3, 4, 5] (by decide) (by decide) := by rfl

/-- `exampleExistBoard = [2, 3, 3, 3, 4, 5]` is a proper $5 \times 6$ Ferrers diagram. -/
instance instIsProperExampleExistBoard : exampleExistBoard.IsProper := by decide

/-- `exampleExistBoard = [2, 3, 3, 3, 4, 5]` contains `20` cells. -/
theorem card_cells_exampleExistBoard : exampleExistBoard.cells.card = 20 := by decide

/-- At minimum rank `d = 4`, `exampleExistBoard.etzionSilbersteinBound 4 = 3`. -/
theorem etzionSilbersteinBound_exampleExistBoard_four :
    exampleExistBoard.etzionSilbersteinBound 4 = 3 := by decide

/-- `(exampleExistBoard, 4)` is MDS-constructible (`κ = 3 = ∑ (|D_i ∩ B| - 3)`). -/
theorem isMDSConstructible_exampleExistBoard_four :
    IsMDSConstructible exampleExistBoard 4 := by
  rw [isMDSConstructible_iff]; decide

/-- At `q = 3`, `(haglundBallPoly exampleExistBoard 3).eval 3 = 243679185`. -/
theorem eval_three_haglundBallPoly_exampleExistBoard_three :
    (haglundBallPoly exampleExistBoard 3).eval 3 = 243679185 := by
  rw [exampleExistBoard_def, eval_haglundBallPoly_ofColHeights]; decide

private theorem eval_two_haglundBallPoly_exampleExistBoard_three :
    (haglundBallPoly exampleExistBoard 3).eval 2 = 291904 := by
  rw [exampleExistBoard_def, eval_haglundBallPoly_ofColHeights]; decide

/-- At `q = 3`, `k = 3`, `d = 4`, the combinatorial existence lower bound on `exampleExistBoard`
equals `345241120940998775695104`. -/
theorem existenceLowerBound_three_exampleExistBoard :
    existenceLowerBound 3 exampleExistBoard 3 4 = 345241120940998775695104 := by
  have hqb3 : qBinom 3 20 3 = 3774141570260554904072200 :=
    qBinom_eq_of_prod 3 20 3 3774141570260554904072200 (by decide)
      (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  have hqb2 : qBinom 3 19 2 = 28142744021332213 :=
    qBinom_eq_of_prod 3 19 2 28142744021332213 (by decide)
      (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  rw [existenceLowerBound_def, card_cells_exampleExistBoard]
  change ((qBinom 3 20 3 : ℕ) : ℤ) -
      (((haglundBallPoly exampleExistBoard 3).eval 3 - 1) / ((3 : ℤ) - 1)) *
        ((qBinom 3 19 2 : ℕ) : ℤ) = 345241120940998775695104
  rw [eval_three_haglundBallPoly_exampleExistBoard_three, hqb3, hqb2]; norm_num

/-- **Non-Constructive Optimality over $\mathbb{F}_3$**: there exists an optimal `3`-dimensional
`[exampleExistBoard, 4]`-space over `ZMod 3` (at least `345241120940998775695104` such spaces). -/
theorem etzionSilbersteinConjectureAt_zmod_three_exampleExistBoard_four :
    EtzionSilbersteinConjectureAt (ZMod 3) exampleExistBoard 4 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine etzionSilbersteinConjectureAt_of_existenceLowerBound_pos (ZMod 3) exampleExistBoard
    (by decide) ?_
  rw [ZMod.card 3, etzionSilbersteinBound_exampleExistBoard_four,
    existenceLowerBound_three_exampleExistBoard]; norm_num

/-- At `q = 2`, `k = 3`, `d = 4`, the combinatorial existence lower bound on `exampleExistBoard`
is negative (`-6510288900541266`). -/
theorem existenceLowerBound_two_exampleExistBoard :
    existenceLowerBound 2 exampleExistBoard 3 4 = -6510288900541266 := by
  have hqb3 : qBinom 2 20 3 = 6862582190715075 :=
    qBinom_eq_of_prod 2 20 3 6862582190715075 (by decide)
      (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  have hqb2 : qBinom 2 19 2 = 45812722347 :=
    qBinom_eq_of_prod 2 19 2 45812722347 (by decide)
      (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  rw [existenceLowerBound_def, card_cells_exampleExistBoard]
  change ((qBinom 2 20 3 : ℕ) : ℤ) -
      (((haglundBallPoly exampleExistBoard 3).eval 2 - 1) / ((2 : ℤ) - 1)) *
        ((qBinom 2 19 2 : ℕ) : ℤ) = -6510288900541266
  rw [eval_two_haglundBallPoly_exampleExistBoard_three, hqb3, hqb2]; norm_num

/-! ### Existence benchmark table: all five parameter rows -/

/-- Row 1 of the existence benchmark table: the $6 \times 7$ proper Ferrers diagram
`[2, 3, 4, 4, 4, 5, 6]`. -/
def tableRow1Board : FerrersBoard 6 7 :=
  FerrersBoard.ofColHeights ![2, 3, 4, 4, 4, 5, 6] (by decide) (by decide)

/-- Definitional unfolding of `tableRow1Board`. -/
theorem tableRow1Board_def :
    tableRow1Board =
      FerrersBoard.ofColHeights ![2, 3, 4, 4, 4, 5, 6] (by decide) (by decide) := by rfl

/-- `tableRow1Board = [2, 3, 4, 4, 4, 5, 6]` is a proper $6 \times 7$ Ferrers diagram. -/
instance instIsProperTableRow1Board : tableRow1Board.IsProper := by decide

/-- At `d = 5`, `tableRow1Board.etzionSilbersteinBound 5 = 3`. -/
theorem etzionSilbersteinBound_tableRow1Board_five :
    tableRow1Board.etzionSilbersteinBound 5 = 3 := by decide

/-- `(tableRow1Board, 5)` is MDS-constructible. -/
theorem isMDSConstructible_tableRow1Board_five : IsMDSConstructible tableRow1Board 5 := by
  rw [isMDSConstructible_iff]; decide

/-- At `q = 3`, `(haglundBallPoly tableRow1Board 4).eval 3 = 1758005469873`. -/
theorem eval_three_haglundBallPoly_tableRow1Board_four :
    (haglundBallPoly tableRow1Board 4).eval 3 = 1758005469873 := by
  rw [tableRow1Board_def, eval_haglundBallPoly_ofColHeights]; decide

/-- Exact value of `existenceLowerBound 3 tableRow1Board 3 5`. -/
theorem existenceLowerBound_tableRow1Board :
    existenceLowerBound 3 tableRow1Board 3 5 = 1058686162291521700807948117598112 := by
  have hcards : tableRow1Board.cells.card = 28 := by decide
  have hqb3 : qBinom 3 28 3 = 1065929058275927374410023613953719480 :=
    qBinom_eq_of_prod 3 28 3 1065929058275927374410023613953719480 (by decide)
      (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  have hqb2 : qBinom 3 27 2 = 1211452854229365777092713 :=
    qBinom_eq_of_prod 3 27 2 1211452854229365777092713 (by decide)
      (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  rw [existenceLowerBound_def, hcards]
  change ((qBinom 3 28 3 : ℕ) : ℤ) -
      (((haglundBallPoly tableRow1Board 4).eval 3 - 1) / ((3 : ℤ) - 1)) *
        ((qBinom 3 27 2 : ℕ) : ℤ) = 1058686162291521700807948117598112
  rw [eval_three_haglundBallPoly_tableRow1Board_four, hqb3, hqb2]; norm_num

/-- Lower bound `105 * 10 ^ 31 < existenceLowerBound 3 tableRow1Board 3 5` (`> 1.05 × 10^33`). -/
theorem lt_existenceLowerBound_tableRow1Board :
    105 * 10 ^ 31 < existenceLowerBound 3 tableRow1Board 3 5 := by
  rw [existenceLowerBound_tableRow1Board]; norm_num

/-- Optimal `3`-dimensional `[tableRow1Board, 5]`-spaces exist over $\mathbb{F}_3$. -/
theorem etzionSilbersteinConjectureAt_zmod_three_tableRow1Board_five :
    EtzionSilbersteinConjectureAt (ZMod 3) tableRow1Board 5 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine etzionSilbersteinConjectureAt_of_existenceLowerBound_pos (ZMod 3) tableRow1Board
    (by decide) ?_
  rw [ZMod.card 3, etzionSilbersteinBound_tableRow1Board_five]
  exact lt_trans (by norm_num) lt_existenceLowerBound_tableRow1Board

/-- Row 2 of the existence benchmark table: the $7 \times 9$ proper Ferrers diagram
`[2, 2, 2, 2, 3, 4, 5, 6, 7]`. -/
def tableRow2Board : FerrersBoard 7 9 :=
  FerrersBoard.ofColHeights ![2, 2, 2, 2, 3, 4, 5, 6, 7] (by decide) (by decide)

/-- Definitional unfolding of `tableRow2Board`. -/
theorem tableRow2Board_def :
    tableRow2Board =
      FerrersBoard.ofColHeights ![2, 2, 2, 2, 3, 4, 5, 6, 7] (by decide) (by decide) := by rfl

/-- `tableRow2Board = [2, 2, 2, 2, 3, 4, 5, 6, 7]` is a proper $7 \times 9$ Ferrers diagram. -/
instance instIsProperTableRow2Board : tableRow2Board.IsProper := by decide

/-- At `d = 3`, `tableRow2Board.etzionSilbersteinBound 3 = 15`. -/
theorem etzionSilbersteinBound_tableRow2Board_three :
    tableRow2Board.etzionSilbersteinBound 3 = 15 := by decide

/-- `(tableRow2Board, 3)` is MDS-constructible. -/
theorem isMDSConstructible_tableRow2Board_three : IsMDSConstructible tableRow2Board 3 := by
  rw [isMDSConstructible_iff]; decide

/-- At `q = 3`, `(haglundBallPoly tableRow2Board 2).eval 3 = 658090035`. -/
theorem eval_three_haglundBallPoly_tableRow2Board_two :
    (haglundBallPoly tableRow2Board 2).eval 3 = 658090035 := by
  rw [tableRow2Board_def, eval_haglundBallPoly_ofColHeights]; decide

/-- Lower bound `178 * 10 ^ 126 < existenceLowerBound 3 tableRow2Board 15 3` (`> 1.78 × 10^128`). -/
theorem lt_existenceLowerBound_tableRow2Board :
    178 * 10 ^ 126 < existenceLowerBound 3 tableRow2Board 15 3 := by
  have hcards : tableRow2Board.cells.card = 33 := by decide
  let v1 : ℕ :=
    11870061413516844670626989358314051420763450510386865778460471491 * 10 ^ 65 +
      23464280129958010937872320815059601668008555729201755775414562800
  let v2 : ℕ :=
    3063870116139329377632978032573469358556155928004235961680623 * 10 ^ 60 +
      978370921702282072980925921436501075869099237172153582004400
  have hqb1 : qBinom 3 33 15 = v1 :=
    qBinom_eq_of_prod 3 33 15 v1
      (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
      (by dsimp only [v1]; simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  have hqb2 : qBinom 3 32 14 = v2 :=
    qBinom_eq_of_prod 3 32 14 v2
      (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
      (by dsimp only [v2]; simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  rw [existenceLowerBound_def, hcards]
  change 178 * 10 ^ 126 < ((qBinom 3 33 15 : ℕ) : ℤ) -
      (((haglundBallPoly tableRow2Board 2).eval 3 - 1) / ((3 : ℤ) - 1)) *
        ((qBinom 3 32 14 : ℕ) : ℤ)
  rw [eval_three_haglundBallPoly_tableRow2Board_two, hqb1, hqb2]
  dsimp only [v1, v2]; norm_num

/-- Optimal `15`-dimensional `[tableRow2Board, 3]`-spaces exist over $\mathbb{F}_3$. -/
theorem etzionSilbersteinConjectureAt_zmod_three_tableRow2Board_three :
    EtzionSilbersteinConjectureAt (ZMod 3) tableRow2Board 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine etzionSilbersteinConjectureAt_of_existenceLowerBound_pos (ZMod 3) tableRow2Board
    (by decide) ?_
  rw [ZMod.card 3, etzionSilbersteinBound_tableRow2Board_three]
  exact lt_trans (by norm_num) lt_existenceLowerBound_tableRow2Board

/-- Row 3 of the existence benchmark table: the $7 \times 10$ proper Ferrers diagram
`[2, 3, 4, 4, 5, 5, 5, 5, 5, 7]`. -/
def tableRow3Board : FerrersBoard 7 10 :=
  FerrersBoard.ofColHeights ![2, 3, 4, 4, 5, 5, 5, 5, 5, 7] (by decide) (by decide)

/-- Definitional unfolding of `tableRow3Board`. -/
theorem tableRow3Board_def :
    tableRow3Board =
      FerrersBoard.ofColHeights ![2, 3, 4, 4, 5, 5, 5, 5, 5, 7] (by decide) (by decide) := by rfl

/-- `tableRow3Board = [2, 3, 4, 4, 5, 5, 5, 5, 5, 7]` is a proper $7 \times 10$ Ferrers diagram. -/
instance instIsProperTableRow3Board : tableRow3Board.IsProper := by decide

/-- At `d = 6`, `tableRow3Board.etzionSilbersteinBound 6 = 2`. -/
theorem etzionSilbersteinBound_tableRow3Board_six :
    tableRow3Board.etzionSilbersteinBound 6 = 2 := by decide

/-- `(tableRow3Board, 6)` is MDS-constructible. -/
theorem isMDSConstructible_tableRow3Board_six : IsMDSConstructible tableRow3Board 6 := by
  rw [isMDSConstructible_iff]; decide

/-- At `q = 2`, `(haglundBallPoly tableRow3Board 5).eval 2 = 11562395992064`. -/
theorem eval_two_haglundBallPoly_tableRow3Board_five :
    (haglundBallPoly tableRow3Board 5).eval 2 = 11562395992064 := by
  rw [tableRow3Board_def, eval_haglundBallPoly_ofColHeights]; decide

/-- Exact value of `existenceLowerBound 2 tableRow3Board 2 6`. -/
theorem existenceLowerBound_tableRow3Board :
    existenceLowerBound 2 tableRow3Board 2 6 = 2915518469308482591664810 := by
  have hcards : tableRow3Board.cells.card = 45 := by decide
  have hqb2 : qBinom 2 45 2 = 206323339880879120297142955 :=
    qBinom_eq_of_prod 2 45 2 206323339880879120297142955 (by decide)
      (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  have hqb1 : qBinom 2 44 1 = 17592186044415 :=
    qBinom_eq_of_prod 2 44 1 17592186044415 (by decide)
      (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  rw [existenceLowerBound_def, hcards]
  change ((qBinom 2 45 2 : ℕ) : ℤ) -
      (((haglundBallPoly tableRow3Board 5).eval 2 - 1) / ((2 : ℤ) - 1)) *
        ((qBinom 2 44 1 : ℕ) : ℤ) = 2915518469308482591664810
  rw [eval_two_haglundBallPoly_tableRow3Board_five, hqb2, hqb1]; norm_num

/-- Lower bound `291 * 10 ^ 22 < existenceLowerBound 2 tableRow3Board 2 6` (`> 2.91 × 10^24`). -/
theorem lt_existenceLowerBound_tableRow3Board :
    291 * 10 ^ 22 < existenceLowerBound 2 tableRow3Board 2 6 := by
  rw [existenceLowerBound_tableRow3Board]; norm_num

/-- Optimal `2`-dimensional `[tableRow3Board, 6]`-spaces exist over $\mathbb{F}_2$. -/
theorem etzionSilbersteinConjectureAt_zmod_two_tableRow3Board_six :
    EtzionSilbersteinConjectureAt (ZMod 2) tableRow3Board 6 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine etzionSilbersteinConjectureAt_of_existenceLowerBound_pos (ZMod 2) tableRow3Board
    (by decide) ?_
  rw [ZMod.card 2, etzionSilbersteinBound_tableRow3Board_six]
  exact lt_trans (by norm_num) lt_existenceLowerBound_tableRow3Board

/-- Row 4 of the existence benchmark table: the $8 \times 9$ proper Ferrers diagram
`[1, 3, 4, 6, 6, 6, 6, 7, 8]`. -/
def tableRow4Board : FerrersBoard 8 9 :=
  FerrersBoard.ofColHeights ![1, 3, 4, 6, 6, 6, 6, 7, 8] (by decide) (by decide)

/-- Definitional unfolding of `tableRow4Board`. -/
theorem tableRow4Board_def :
    tableRow4Board =
      FerrersBoard.ofColHeights ![1, 3, 4, 6, 6, 6, 6, 7, 8] (by decide) (by decide) := by rfl

/-- `tableRow4Board = [1, 3, 4, 6, 6, 6, 6, 7, 8]` is a proper $8 \times 9$ Ferrers diagram. -/
instance instIsProperTableRow4Board : tableRow4Board.IsProper := by decide

/-- At `d = 7`, `tableRow4Board.etzionSilbersteinBound 7 = 3`. -/
theorem etzionSilbersteinBound_tableRow4Board_seven :
    tableRow4Board.etzionSilbersteinBound 7 = 3 := by decide

/-- `(tableRow4Board, 7)` is MDS-constructible. -/
theorem isMDSConstructible_tableRow4Board_seven : IsMDSConstructible tableRow4Board 7 := by
  rw [isMDSConstructible_iff]; decide

/-- At `q = 4`, `(haglundBallPoly tableRow4Board 6).eval 4 = 700919180617330251828035584`. -/
theorem eval_four_haglundBallPoly_tableRow4Board_six :
    (haglundBallPoly tableRow4Board 6).eval 4 = 700919180617330251828035584 := by
  rw [tableRow4Board_def, eval_haglundBallPoly_ofColHeights]; decide

/-- Lower bound `110 * 10 ^ 77 < existenceLowerBound 4 tableRow4Board 3 7` (`> 1.10 × 10^79`). -/
theorem lt_existenceLowerBound_tableRow4Board :
    110 * 10 ^ 77 < existenceLowerBound 4 tableRow4Board 3 7 := by
  have hcards : tableRow4Board.cells.card = 47 := by decide
  let v1 : ℕ :=
    4282779744765716646647843705387665122836 * 10 ^ 40 +
      5348620337767133548164024585685126908133
  let v2 : ℕ := 136221825854745676298519735609145256401067891427528613
  have hqb3 : qBinom 4 47 3 = v1 :=
    qBinom_eq_of_prod 4 47 3 v1 (by decide)
      (by dsimp only [v1]; simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  have hqb2 : qBinom 4 46 2 = v2 :=
    qBinom_eq_of_prod 4 46 2 v2 (by decide)
      (by dsimp only [v2]; simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  rw [existenceLowerBound_def, hcards]
  change 110 * 10 ^ 77 < ((qBinom 4 47 3 : ℕ) : ℤ) -
      (((haglundBallPoly tableRow4Board 6).eval 4 - 1) / ((4 : ℤ) - 1)) *
        ((qBinom 4 46 2 : ℕ) : ℤ)
  rw [eval_four_haglundBallPoly_tableRow4Board_six, hqb3, hqb2]
  dsimp only [v1, v2]; norm_num

/-- Optimal `3`-dimensional `[tableRow4Board, 7]`-spaces exist over $\mathbb{F}_4$
(`GaloisField 2 2`). -/
theorem etzionSilbersteinConjectureAt_galoisField_four_tableRow4Board_seven :
    EtzionSilbersteinConjectureAt (GaloisField 2 2) tableRow4Board 7 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  refine etzionSilbersteinConjectureAt_of_existenceLowerBound_pos (GaloisField 2 2)
    tableRow4Board (by decide) ?_
  rw [hcard, etzionSilbersteinBound_tableRow4Board_seven]
  exact lt_trans (by norm_num) lt_existenceLowerBound_tableRow4Board

/-- Row 5 of the existence benchmark table: the $9 \times 9$ proper Ferrers diagram
`[4, 6, 6, 6, 7, 7, 7, 8, 9]`. -/
def tableRow5Board : FerrersBoard 9 9 :=
  FerrersBoard.ofColHeights ![4, 6, 6, 6, 7, 7, 7, 8, 9] (by decide) (by decide)

/-- Definitional unfolding of `tableRow5Board`. -/
theorem tableRow5Board_def :
    tableRow5Board =
      FerrersBoard.ofColHeights ![4, 6, 6, 6, 7, 7, 7, 8, 9] (by decide) (by decide) := by rfl

/-- `tableRow5Board = [4, 6, 6, 6, 7, 7, 7, 8, 9]` is a proper $9 \times 9$ Ferrers diagram. -/
instance instIsProperTableRow5Board : tableRow5Board.IsProper := by
  rw [tableRow5Board_def, FerrersBoard.isProper_ofColHeights_iff]
  exact ⟨by decide, by decide, by decide⟩

/-- At `d = 8`, `tableRow5Board.etzionSilbersteinBound 8 = 3`. -/
theorem etzionSilbersteinBound_tableRow5Board_eight :
    tableRow5Board.etzionSilbersteinBound 8 = 3 := by
  rw [tableRow5Board_def, etzionSilbersteinBound_ofColHeights_eq _ _ _ (by decide)]; decide

/-- `(tableRow5Board, 8)` is MDS-constructible. -/
theorem isMDSConstructible_tableRow5Board_eight : IsMDSConstructible tableRow5Board 8 := by
  rw [isMDSConstructible_iff, etzionSilbersteinBound_tableRow5Board_eight]
  refine ⟨by decide, by decide, ?_⟩
  simp only [tableRow5Board_def, diagCard_ofColHeights_eq]
  decide

/-- At `q = 5`,
`(haglundBallPoly tableRow5Board 7).eval 5 = 24027194929907219080962240695953369140625`. -/
theorem eval_five_haglundBallPoly_tableRow5Board_seven :
    (haglundBallPoly tableRow5Board 7).eval 5 =
      24027194929907219080962240695953369140625 := by
  rw [tableRow5Board_def, eval_haglundBallPoly_ofColHeights]; decide

/-- Lower bound `619 * 10 ^ 116 < existenceLowerBound 5 tableRow5Board 3 8` (`> 6.19 × 10^118`). -/
theorem lt_existenceLowerBound_tableRow5Board :
    619 * 10 ^ 116 < existenceLowerBound 5 tableRow5Board 3 8 := by
  have hcards : tableRow5Board.cells.card = 60 := by
    rw [tableRow5Board.card_cells_eq_sum_colHeight]
    simp only [tableRow5Board_def, FerrersBoard.colHeight_ofColHeights]; decide
  let v1 : ℕ :=
    438528526075169659053111163256488411001406655913290551472920 * 10 ^ 60 +
      393692253921441868750357583550979275970661625271082244893556
  let v2 : ℕ :=
    6269303204385533375833261531851976948365 * 10 ^ 40 +
      9994623499696804932076095913847287495931
  have hqb3 : qBinom 5 60 3 = v1 :=
    qBinom_eq_of_prod 5 60 3 v1 (by decide)
      (by dsimp only [v1]; simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  have hqb2 : qBinom 5 59 2 = v2 :=
    qBinom_eq_of_prod 5 59 2 v2 (by decide)
      (by dsimp only [v2]; simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  rw [existenceLowerBound_def, hcards]
  change 619 * 10 ^ 116 < ((qBinom 5 60 3 : ℕ) : ℤ) -
      (((haglundBallPoly tableRow5Board 7).eval 5 - 1) / ((5 : ℤ) - 1)) *
        ((qBinom 5 59 2 : ℕ) : ℤ)
  rw [eval_five_haglundBallPoly_tableRow5Board_seven, hqb3, hqb2]
  dsimp only [v1, v2]; norm_num

/-- Scoped primality witness for `5`, enabling `Field (ZMod 5)` in theorem signatures. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Optimal `3`-dimensional `[tableRow5Board, 8]`-spaces exist over $\mathbb{F}_5$. -/
theorem etzionSilbersteinConjectureAt_zmod_five_tableRow5Board_eight :
    EtzionSilbersteinConjectureAt (ZMod 5) tableRow5Board 8 := by
  refine etzionSilbersteinConjectureAt_of_existenceLowerBound_pos (ZMod 5) tableRow5Board
    (by decide) ?_
  rw [ZMod.card 5, etzionSilbersteinBound_tableRow5Board_eight]
  exact lt_trans (by norm_num) lt_existenceLowerBound_tableRow5Board

end Papers.arxiv_2209_05114
