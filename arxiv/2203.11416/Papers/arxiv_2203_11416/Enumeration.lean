module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brody Lynch, Yihan Qin, "Statistics on
   Almost-Fibonacci Pattern-Avoiding Permutations", arXiv:2203.11416 (v1),
   https://arxiv.org/abs/2203.11416. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11416.StructureA
public import Papers.arxiv_2203_11416.StructureB
public import Papers.arxiv_2203_11416.FibonacciTilings

/-!
# Enumeration of Almost-Fibonacci Permutations (`arXiv:2203.11416`)

Algebraic sum-reduction and bijective `{1, 2}`-board tiling proofs of the enumeration theorems
`|Av_n(A₁)| = |Av_n(A₂)| = |Av_n(B₁)| = |Av_n(B₂)| = F_{n+1} - 1` for all `n ≥ 1`, proved under
standard Lean axioms.

## Main declarations

- **Algebraic sum reductions and unbalanced Wilf-equivalence**: `card_avA1_eq_sum`,
  `card_avA2_eq_sum`, `card_avB1_eq_sum`, `card_avB2_eq_sum`, `card_avA1`, `card_avA2`,
  `card_avB1`, `card_avB2`, `card_avA1_eq_card_avA2_eq_card_avB1_eq_card_avB2`.
- **Bijection `φ` (`Av(A₁)`, `Av(A₂)`)**: `dmDominoWord`, `dmDominoWord_mem_boardWords`,
  `dmDominoTiling`, `phiA1Equiv`, `phiA2Equiv`, `phiA1TilingEquiv`, `phiA2TilingEquiv`, evaluation
  and inverse formulas, `phiA1Equiv_example_214356`, `phiA1Equiv_example_143265`,
  `card_avA1_of_tiling`, `card_avA2_of_tiling`.
- **Bijection `ρ` (`Av(B₁)`, `Av(B₂)`)**: `allMonominoWord`, `allMonominoWord_mem_boardWords`,
  `allMonominoTiling`, `rhoB1Equiv`, `rhoB2Equiv`, `rhoB1TilingEquiv`, `rhoB2TilingEquiv`,
  evaluation and inverse formulas, `rhoB1Equiv_example_3215467`, `rhoB1Equiv_example_1235476`,
  `rhoB2Equiv_example_1235476`, `card_avB1_of_tiling`, `card_avB2_of_tiling`.

## Source correspondence

- Section 1 (`main.tex:109-111`): `card_avA1_eq_card_avA2_eq_card_avB1_eq_card_avB2`.
- Section 2, Theorem 2.4 (`\label{2.4}`, `main.tex:235-279`): `card_avA1_eq_sum`,
  `card_avA2_eq_sum`, `card_avA1`, `card_avA2`, `phiA1Equiv`, `phiA2Equiv`, `phiA1TilingEquiv`,
  `phiA2TilingEquiv`, `phiA1Equiv_example_*`, `card_avA1_of_tiling`, `card_avA2_of_tiling`.
- Section 2, Theorem 2.7 (`\label{2.7}`, `main.tex:360-388`): `card_avB1_eq_sum`,
  `card_avB2_eq_sum`, `card_avB1`, `card_avB2`, `rhoB1Equiv`, `rhoB2Equiv`, `rhoB1TilingEquiv`,
  `rhoB2TilingEquiv`, `rhoB1Equiv_example_*`, `rhoB2Equiv_example_1235476`,
  `card_avB1_of_tiling`, `card_avB2_of_tiling`.

## Notes

In the first proof of Theorem 2.7, summing over lengths `k ≥ 2` of the prefix `π` requires
`k ≤ n - 1` (since `|π ⊖ 1| = k + 1 ≤ n`), giving
`∑_{k=2}^{n-1} F_{n-k-1} = ∑_{j=0}^{n-3} F_j = F_{n-1} - 1` rather than summing up to `k = n`.
-/

public section

namespace Papers.arxiv_2203_11416

open Equiv (Perm)
open Equiv.Perm PatternPerm Finpartition Finset

/-! ### 1. Algebraic sum-reduction proofs of Theorems 2.4 and 2.7 -/

section AlgebraicEnumeration

private lemma card_decomp_eq_sum_range {n : ℕ} {S : Finset (Perm (Fin n))}
    (e : S ≃ avFib n ⊕ (Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1)) :
    S.card = fibSeq n + ∑ t ∈ Finset.range (n - 2), fibSeq t := by
  let eSig : (Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1) ≃ (Σ i : Fin (n - 2), avFib i.1) :=
    ⟨fun ⟨t, τ⟩ ↦ ⟨⟨t.1, by have := t.2; omega⟩, τ⟩,
     fun ⟨i, τ⟩ ↦ ⟨⟨i.1, by have := i.isLt; omega⟩, τ⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.card_coe, Fintype.card_congr (e.trans (Equiv.sumCongr (Equiv.refl _) eSig)),
    Fintype.card_sum, Fintype.card_coe, card_avFib, Fintype.card_sigma]
  simp only [Fintype.card_coe, card_avFib, Fin.sum_univ_eq_sum_range]

private lemma card_decomp_eq_sum_Icc {n : ℕ} {S : Finset (Perm (Fin n))}
    (e : S ≃ avFib n ⊕ (Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1)) (hn : 3 ≤ n) :
    S.card = fibSeq n + ∑ j ∈ Finset.Icc 0 (n - 3), fibSeq j := by
  rw [card_decomp_eq_sum_range e]; congr 1
  exact Finset.sum_congr (by ext j; simp only [Finset.mem_range, Finset.mem_Icc]; omega)
    fun _ _ ↦ rfl

private lemma card_decomp_eq_fib {n : ℕ} (hn : 1 ≤ n) {S : Finset (Perm (Fin n))}
    (e : S ≃ avFib n ⊕ (Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1)) :
    S.card = fibSeq (n + 1) - 1 := by
  rw [card_decomp_eq_sum_range e, sum_fibSeq_range]
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl <;>
      simp [fibSeq_zero, fibSeq_one, fibSeq_add_two]
  · rw [show n - 2 + 1 = n - 1 by omega, show n + 1 = (n - 1) + 2 by omega,
      fibSeq_add_two (n - 1), show n - 1 + 1 = n by omega]
    have hpos : 1 ≤ fibSeq (n - 1) := fibSeq_pos (n - 1); omega

/-- Sum decomposition of `|Av_n(A₁)|` for `3 ≤ n`. -/
theorem card_avA1_eq_sum {n : ℕ} (hn : 3 ≤ n) :
    (avA1 n).card = fibSeq n + ∑ j ∈ Finset.Icc 0 (n - 3), fibSeq j :=
  card_decomp_eq_sum_Icc (avA1DecompEquiv n) hn
/-- Sum decomposition of `|Av_n(A₂)|` for `3 ≤ n`. -/
theorem card_avA2_eq_sum {n : ℕ} (hn : 3 ≤ n) :
    (avA2 n).card = fibSeq n + ∑ j ∈ Finset.Icc 0 (n - 3), fibSeq j :=
  card_decomp_eq_sum_Icc (avA2DecompEquiv n) hn
/-- Sum decomposition of `|Av_n(B₁)|` for `3 ≤ n`. -/
theorem card_avB1_eq_sum {n : ℕ} (hn : 3 ≤ n) :
    (avB1 n).card = fibSeq n + ∑ j ∈ Finset.Icc 0 (n - 3), fibSeq j :=
  card_decomp_eq_sum_Icc (avB1DecompEquiv n) hn
/-- Sum decomposition of `|Av_n(B₂)|` for `3 ≤ n`. -/
theorem card_avB2_eq_sum {n : ℕ} (hn : 3 ≤ n) :
    (avB2 n).card = fibSeq n + ∑ j ∈ Finset.Icc 0 (n - 3), fibSeq j :=
  card_decomp_eq_sum_Icc (avB2DecompEquiv n) hn

/-- Algebraic enumeration of `Av_n(A₁)`: `|Av_n(A₁)| = F_{n+1} - 1` for all `n ≥ 1`. -/
theorem card_avA1 {n : ℕ} (hn : 1 ≤ n) : (avA1 n).card = fibSeq (n + 1) - 1 :=
  card_decomp_eq_fib hn (avA1DecompEquiv n)
/-- Algebraic enumeration of `Av_n(A₂)`: `|Av_n(A₂)| = F_{n+1} - 1` for all `n ≥ 1`. -/
theorem card_avA2 {n : ℕ} (hn : 1 ≤ n) : (avA2 n).card = fibSeq (n + 1) - 1 :=
  card_decomp_eq_fib hn (avA2DecompEquiv n)
/-- Algebraic enumeration of `Av_n(B₁)`: `|Av_n(B₁)| = F_{n+1} - 1` for all `n ≥ 1`. -/
theorem card_avB1 {n : ℕ} (hn : 1 ≤ n) : (avB1 n).card = fibSeq (n + 1) - 1 :=
  card_decomp_eq_fib hn (avB1DecompEquiv n)
/-- Algebraic enumeration of `Av_n(B₂)`: `|Av_n(B₂)| = F_{n+1} - 1` for all `n ≥ 1`. -/
theorem card_avB2 {n : ℕ} (hn : 1 ≤ n) : (avB2 n).card = fibSeq (n + 1) - 1 :=
  card_decomp_eq_fib hn (avB2DecompEquiv n)

/-- Unbalanced Wilf-equivalence: for all `n ≥ 1`,
`|Av_n(A₁)| = |Av_n(A₂)| = |Av_n(B₁)| = |Av_n(B₂)| = F_{n+1} - 1`. -/
theorem card_avA1_eq_card_avA2_eq_card_avB1_eq_card_avB2 {n : ℕ} (hn : 1 ≤ n) :
    (avA1 n).card = (avA2 n).card ∧ (avA2 n).card = (avB1 n).card ∧
      (avB1 n).card = (avB2 n).card ∧ (avB2 n).card = fibSeq (n + 1) - 1 :=
  ⟨(card_avA1 hn).trans (card_avA2 hn).symm, (card_avA2 hn).trans (card_avB1 hn).symm,
    (card_avB1 hn).trans (card_avB2 hn).symm, card_avB2 hn⟩

end AlgebraicEnumeration

/-! ### 2. Shared word splitting at first `2` and tiling-equivalence helpers -/

section SharedWordHelpers

private def splitAtFirstTwo : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | 1 :: t => let p := splitAtFirstTwo t; (p.1 + 1, p.2)
  | _ :: t => (0, t)

private lemma splitAtFirstTwo_replicate_append (m : ℕ) (s : List ℕ) :
    splitAtFirstTwo (List.replicate m 1 ++ 2 :: s) = (m, s) := by
  induction m with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, splitAtFirstTwo, ih]

private lemma splitAtFirstTwo_spec : ∀ (w : List ℕ) {N : ℕ},
    w ∈ boardWords ({1, 2} : Set ℕ) N → w ≠ List.replicate N 1 →
      (splitAtFirstTwo w).1 + 2 + (splitAtFirstTwo w).2.sum = N ∧
        (splitAtFirstTwo w).2 ∈ boardWords ({1, 2} : Set ℕ) (splitAtFirstTwo w).2.sum ∧
        w = List.replicate (splitAtFirstTwo w).1 1 ++ 2 :: (splitAtFirstTwo w).2
  | [], N, hw, hne => by
    have hsum : N = 0 := by simpa using (mem_boardWords.mp hw).1.symm
    subst hsum; exact absurd rfl hne
  | l :: t, N, hw, hne => by
    rcases cons_mem_boardWords_iff.mp hw with ⟨_, _, hlmem, ht⟩
    rcases Set.mem_insert_iff.mp hlmem with rfl | hl2
    · obtain ⟨hsum, htbw, hweq⟩ := splitAtFirstTwo_spec t ht fun heq ↦
        hne <| by rw [heq, ← List.replicate_succ]; congr 1; omega
      have h1 : splitAtFirstTwo (1 :: t) = ((splitAtFirstTwo t).1 + 1, (splitAtFirstTwo t).2) :=
        rfl
      simp only [h1]
      exact ⟨by omega, htbw, by rw [List.replicate_succ, List.cons_append, ← hweq]⟩
    · have hl2' : l = 2 := by simpa using hl2
      subst hl2'; have htsum : t.sum = N - 2 := (mem_boardWords.mp ht).1
      have h2 : splitAtFirstTwo (2 :: t) = (0, t) := rfl
      simp only [h2]; exact ⟨by omega, htsum ▸ ht, rfl⟩

private lemma replicate_one_append_cons_two_mem_boardWords {m t : ℕ} {s : List ℕ}
    (hs : s ∈ boardWords ({1, 2} : Set ℕ) t) :
    List.replicate m 1 ++ 2 :: s ∈ boardWords ({1, 2} : Set ℕ) (m + 2 + t) := by
  have hmem := mem_boardWords.mp hs
  refine mem_boardWords.mpr ⟨by simp [hmem.1]; omega, fun l hl ↦ ?_⟩
  rcases List.mem_append.mp hl with h1 | h2
  · rcases List.eq_of_mem_replicate h1 with rfl; exact ⟨le_rfl, by simp⟩
  · rcases List.mem_cons.mp h2 with rfl | hs'
    · exact ⟨by omega, by simp⟩
    · exact hmem.2 l hs'

private lemma fibToBoardWordEquiv_castPerm {a b : ℕ} (h : a = b) {ω : Perm (Fin a)}
    (hω : ω ∈ avFib a) (hω' : castPerm h ω ∈ avFib b := (castPerm_mem_avFib_iff h ω).mpr hω) :
    (fibToBoardWordEquiv b ⟨castPerm h ω, hω'⟩).1 = (fibToBoardWordEquiv a ⟨ω, hω⟩).1 := by
  subst h; simp

private lemma fibToBoardWordEquiv_symm_heq {a b : ℕ} (hab : a = b) {u v : List ℕ} (huv : u = v)
    (ha : u ∈ boardWords ({1, 2} : Set ℕ) a) (hb : v ∈ boardWords ({1, 2} : Set ℕ) b) :
    HEq ((fibToBoardWordEquiv a).symm ⟨u, ha⟩) ((fibToBoardWordEquiv b).symm ⟨v, hb⟩) := by
  subst hab; subst huv; rfl

private lemma fibToBoardWordEquiv_symm_zero_add_one (w : List ℕ)
    (hw : w ∈ boardWords ({1, 2} : Set ℕ) (0 + 1)) :
    ((fibToBoardWordEquiv (0 + 1)).symm ⟨w, hw⟩).1 = 1 :=
  fibToBoardWordEquiv_symm_one ⟨w, hw⟩

private lemma permDirectSum_assoc {a b c : ℕ}
    (π₁ : Perm (Fin a)) (π₂ : Perm (Fin b)) (π₃ : Perm (Fin c)) :
    castPerm (Nat.add_assoc a b c) (permDirectSum (permDirectSum π₁ π₂) π₃) =
      permDirectSum π₁ (permDirectSum π₂ π₃) := by
  ext x; rw [val_castPerm]
  by_cases hxa : x.val < a
  · rw [val_permDirectSum_lt _ _ (by simp only [Fin.val_cast]; omega),
      val_permDirectSum_lt _ _ (by simp only [Fin.val_cast]; exact hxa),
      val_permDirectSum_lt _ _ hxa]; rfl
  · by_cases hxab : x.val < a + b
    · rw [val_permDirectSum_lt _ _ (by simp only [Fin.val_cast]; omega),
        val_permDirectSum_ge _ _ (by simp only [Fin.val_cast]; omega),
        val_permDirectSum_ge _ _ (by omega),
        val_permDirectSum_lt _ _ (by dsimp only; omega)]; rfl
    · rw [val_permDirectSum_ge _ _ (by simp only [Fin.val_cast]; omega),
        val_permDirectSum_ge _ _ (by omega),
        val_permDirectSum_ge _ _ (by dsimp only; omega)]
      have h1 : (⟨(x.cast (Nat.add_assoc a b c).symm).val - (a + b),
          by have := x.isLt; simp only [Fin.val_cast]; omega⟩ : Fin c) =
          ⟨(⟨x.val - a, by have := x.isLt; omega⟩ : Fin (b + c)).val - b,
            by have := x.isLt; simp only; omega⟩ := Fin.ext (by simp; omega)
      rw [h1]; omega

private noncomputable def boardWordsOneTwoNeEquivTilingsNe (N : ℕ) (w₀ : List ℕ)
    (hw₀ : w₀ ∈ boardWords ({1, 2} : Set ℕ) N) (T₀ : Finpartition (Finset.Icc 1 N))
    (hT₀ : T₀ = boardTilingOfWord N w₀) :
    {w : boardWords ({1, 2} : Set ℕ) N // w.1 ≠ w₀} ≃
      {T : boardTilings ({1, 2} : Set ℕ) N // T.1 ≠ T₀} :=
  let e := (boardTilingsEquivWords ({1, 2} : Set ℕ) N).symm.trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_boardTilings.symm)
  { toFun := fun w ↦ ⟨e w.1, fun h ↦ w.2 <| by
      simpa [e, wordOfBoardTiling_boardTilingOfWord hw₀, wordOfBoardTiling_boardTilingOfWord w.1.2]
        using congrArg wordOfBoardTiling (h.trans hT₀)⟩
    invFun := fun T ↦ ⟨e.symm T.1, fun h ↦ T.2 <| by
      have hT := mem_boardTilings.mp T.1.2
      simpa [e, hT₀, boardTilingOfWord_wordOfBoardTiling hT]
        using congrArg (fun x ↦ boardTilingOfWord N x) h⟩
    left_inv := fun w ↦ Subtype.ext (e.symm_apply_apply w.1)
    right_inv := fun T ↦ Subtype.ext (e.apply_symm_apply T.1) }

private lemma coe_boardWordsNeEquivTilingsNe_apply {N : ℕ} {w₀ : List ℕ}
    {hw₀ : w₀ ∈ boardWords ({1, 2} : Set ℕ) N} {T₀ : Finpartition (Finset.Icc 1 N)}
    {hT₀ : T₀ = boardTilingOfWord N w₀} (w : {w : boardWords ({1, 2} : Set ℕ) N // w.1 ≠ w₀}) :
    ((boardWordsOneTwoNeEquivTilingsNe N w₀ hw₀ T₀ hT₀ w).1 : Finpartition (Finset.Icc 1 N)) =
      boardTilingOfWord N w.1.1 := by
  rw [boardWordsOneTwoNeEquivTilingsNe]
  exact Finpartition.coe_boardTilingsEquivWords_symm_apply _

private lemma card_subtype_ne_of_mem {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
    (hx : x ∈ S) : Fintype.card {y : S // y.1 ≠ x} = S.card - 1 := by
  rw [← Finset.card_erase_of_mem hx, ← Fintype.card_coe]
  exact Fintype.card_congr
    ⟨fun y ↦ ⟨y.1.1, Finset.mem_erase.mpr ⟨y.2, y.1.2⟩⟩,
     fun y ↦ ⟨⟨y.1, (Finset.mem_erase.mp y.2).2⟩, (Finset.mem_erase.mp y.2).1⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma card_of_tiling_ne {n : ℕ} {S : Finset (Perm (Fin n))}
    {T₀ : Finpartition (Finset.Icc 1 (n + 1))}
    (hT₀ : T₀ ∈ boardTilings ({1, 2} : Set ℕ) (n + 1))
    (e : S ≃ {T : boardTilings ({1, 2} : Set ℕ) (n + 1) // T.1 ≠ T₀}) :
    S.card = fibSeq (n + 1) - 1 := by
  rw [← Fintype.card_coe, Fintype.card_congr e, card_subtype_ne_of_mem hT₀,
    Finpartition.card_boardTilings_one_two, fibSeq_def]

private lemma symm_val_eq_of_apply {α β : Type*} {S : Finset α} (e : S ≃ β)
    {x : α} (hx : x ∈ S) {y : β} (h : e ⟨x, hx⟩ = y) : (e.symm y).1 = x :=
  congrArg (fun z : S ↦ z.1) (h ▸ e.symm_apply_apply ⟨x, hx⟩)

private lemma example_word_of_symm {n : ℕ} {S : Finset (Perm (Fin n))} {w₀ : List ℕ}
    (e : S ≃ {w : boardWords ({1, 2} : Set ℕ) (n + 1) // w.1 ≠ w₀})
    (w : List ℕ) (hw : w ∈ boardWords ({1, 2} : Set ℕ) (n + 1)) (hne : w ≠ w₀)
    (x : Perm (Fin n)) (h : (e.symm ⟨⟨w, hw⟩, hne⟩).1 = x) :
    ∃ hx : x ∈ S, (e ⟨x, hx⟩).1.1 = w :=
  ⟨h ▸ (e.symm _).2, by
    have hs : (⟨x, h ▸ (e.symm _).2⟩ : S) = e.symm _ := Subtype.ext h.symm
    rw [hs, e.apply_symm_apply]⟩

end SharedWordHelpers

/-! ### 3. Proof 2 of Theorem 2.4: Tiling bijection `φ` -/

section PhiBijection

/-- The excluded word `d m^{n-1} = [2, 1, ..., 1]` of sum `n + 1` for `1 ≤ n`. -/
def dmDominoWord (n : ℕ) : List ℕ := 2 :: List.replicate (n - 1) 1

theorem dmDominoWord_def (n : ℕ) :
    dmDominoWord n = 2 :: List.replicate (n - 1) 1 := by rfl

theorem dmDominoWord_mem_boardWords {n : ℕ} (hn : 1 ≤ n) :
    dmDominoWord n ∈ boardWords ({1, 2} : Set ℕ) (n + 1) := by
  rw [dmDominoWord_def, cons_mem_boardWords_iff]
  refine ⟨by omega, by omega, by simp, mem_boardWords.mpr ⟨by simp, fun l hl ↦ ?_⟩⟩
  rcases List.eq_of_mem_replicate hl with rfl; exact ⟨le_rfl, by simp⟩

/-- The excluded domino-leading board tiling of `[n + 1]`. -/
def dmDominoTiling (n : ℕ) : Finpartition (Finset.Icc 1 (n + 1)) :=
  Finpartition.boardTilingOfWord (n + 1) (dmDominoWord n)

theorem dmDominoTiling_def (n : ℕ) :
    dmDominoTiling n = Finpartition.boardTilingOfWord (n + 1) (dmDominoWord n) := by rfl

theorem dmDominoTiling_mem_boardTilings {n : ℕ} (hn : 1 ≤ n) :
    dmDominoTiling n ∈ boardTilings ({1, 2} : Set ℕ) (n + 1) :=
  boardTilingOfWord_mem_boardTilings (dmDominoWord_mem_boardWords hn)

theorem wordOfBoardTiling_dmDominoTiling {n : ℕ} (hn : 1 ≤ n) :
    wordOfBoardTiling (dmDominoTiling n) = dmDominoWord n :=
  wordOfBoardTiling_boardTilingOfWord (dmDominoWord_mem_boardWords hn)

theorem cons_two_replicate_cons_two_mem {n m t : ℕ} (h : m + 3 + t = n) {s : List ℕ}
    (hs : s ∈ boardWords ({1, 2} : Set ℕ) t) :
    2 :: (List.replicate m 1 ++ 2 :: s) ∈ boardWords ({1, 2} : Set ℕ) (n + 1) :=
  cons_mem_boardWords_iff.mpr ⟨by omega, by omega, by simp, by
    simpa [show m + 2 + t = n - 1 by omega]
      using replicate_one_append_cons_two_mem_boardWords (m := m) hs⟩

theorem cons_two_replicate_cons_two_ne_dm (n m : ℕ) (s : List ℕ) :
    2 :: (List.replicate m 1 ++ 2 :: s) ≠ dmDominoWord n := fun heq ↦ by
  have hc := congrArg (List.count 2) (List.cons.inj heq).2
  rw [List.count_append, List.count_cons_self, List.count_replicate,
    List.count_replicate] at hc; simp at hc

private def contractMiddleBlock {n m t : ℕ} (h : m + 3 + t = n) (τ : avFib t) :
    avFib (n - 1) :=
  ⟨castPerm (by omega : m + 2 + t = n - 1)
    (permDirectSum (permDirectSum (1 : Perm (Fin m)) (Fin.revPerm : Perm (Fin 2))) τ.1),
    (castPerm_mem_avFib_iff _ _).mpr ((permDirectSum_mem_avFib_iff _ _).mpr
      ⟨(permDirectSum_mem_avFib_iff _ _).mpr
        ⟨one_mem_avFib m, revPerm_fin_two_mem_avFib⟩, τ.2⟩)⟩

private lemma invCount_contractMiddleBlock {n m t : ℕ} (h : m + 3 + t = n) (τ : avFib t) :
    invCount (contractMiddleBlock h τ).1 = 1 + invCount τ.1 := by
  change invCount (castPerm _ (permDirectSum (permDirectSum (1 : Perm (Fin m)) Fin.revPerm) τ.1)) =
    1 + invCount τ.1
  rw [invCount_castPerm, invCount_permDirectSum, invCount_permDirectSum, invCount_one,
    invCount_revPerm, Nat.choose_self]

private lemma fibToBoardWordEquiv_contractMiddleBlock {n m t : ℕ} (h : m + 3 + t = n)
    (τ : avFib t) :
    (fibToBoardWordEquiv (n - 1) (contractMiddleBlock h τ)).1 =
      List.replicate m 1 ++ 2 :: (fibToBoardWordEquiv t τ).1 := by
  let τ' : avFib (2 + t) := ⟨permDirectSum (Fin.revPerm : Perm (Fin 2)) τ.1,
    (permDirectSum_mem_avFib_iff _ _).mpr ⟨revPerm_fin_two_mem_avFib, τ.2⟩⟩
  have hmem : permDirectSum (1 : Perm (Fin m)) τ'.1 ∈ avFib (m + (2 + t)) :=
    (permDirectSum_mem_avFib_iff _ _).mpr ⟨one_mem_avFib m, τ'.2⟩
  have hcast : contractMiddleBlock h τ =
      ⟨castPerm (by omega : m + (2 + t) = n - 1) (permDirectSum (1 : Perm (Fin m)) τ'.1),
        (castPerm_mem_avFib_iff _ _).mpr hmem⟩ := Subtype.ext <| by
    change castPerm (by omega : m + 2 + t = n - 1)
      (permDirectSum (permDirectSum (1 : Perm (Fin m)) Fin.revPerm) τ.1) =
      castPerm (by omega : m + (2 + t) = n - 1)
        (permDirectSum (1 : Perm (Fin m)) (permDirectSum Fin.revPerm τ.1))
    rw [← permDirectSum_assoc (1 : Perm (Fin m)) Fin.revPerm τ.1, castPerm_castPerm]
  rw [hcast, fibToBoardWordEquiv_castPerm (by omega) hmem,
    fibToBoardWordEquiv_permDirectSum_one_replicate, fibToBoardWordEquiv_permDirectSum_revPerm_left]

private lemma cons_two_contractMiddleBlock_ne_dm {n m t : ℕ} (h : m + 3 + t = n) (τ : avFib t) :
    2 :: (fibToBoardWordEquiv (n - 1) (contractMiddleBlock h τ)).1 ≠ dmDominoWord n := by
  intro heq; rw [dmDominoWord_def] at heq
  have hc := (eq_replicate_one_iff_count_two
    (fibToBoardWordEquiv (n - 1) (contractMiddleBlock h τ)).2).mp (List.cons.inj heq).2
  rw [count_two_fibToBoardWordEquiv, invCount_contractMiddleBlock] at hc; omega

private noncomputable def avFibSumEquivBoardWordsNeDm (n : ℕ) (hn : 1 ≤ n) :
    (avFib n ⊕ (Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1)) ≃
      {w : boardWords ({1, 2} : Set ℕ) (n + 1) // w.1 ≠ dmDominoWord n} where
  toFun := Sum.elim
    (fun ω ↦ ⟨⟨1 :: (fibToBoardWordEquiv n ω).1,
      cons_mem_boardWords_iff.mpr ⟨le_rfl, by omega, by simp, (fibToBoardWordEquiv n ω).2⟩⟩,
      by simp [dmDominoWord_def]⟩)
    (fun p ↦
      let h : (n - 3 - p.1.1) + 3 + p.1.1 = n := by have := p.1.2; omega
      ⟨⟨2 :: (fibToBoardWordEquiv (n - 1) (contractMiddleBlock h p.2)).1,
        cons_mem_boardWords_iff.mpr ⟨by omega, by omega, by simp,
          (fibToBoardWordEquiv (n - 1) (contractMiddleBlock h p.2)).2⟩⟩,
        cons_two_contractMiddleBlock_ne_dm h p.2⟩)
  invFun w := match hw : w.1.1 with
    | [] => False.elim <| by have hs := (mem_boardWords.mp w.1.2).1; rw [hw] at hs; simp at hs
    | l :: u => if hl1 : l = 1 then
        Sum.inl ((fibToBoardWordEquiv n).symm ⟨u, by
          have ht := (cons_mem_boardWords_iff.mp (hw ▸ w.1.2)).2.2.2
          rwa [hl1, show n + 1 - 1 = n by omega] at ht⟩)
      else
        have hc := cons_mem_boardWords_iff.mp (hw ▸ w.1.2)
        have hl2 : l = 2 := Or.elim hc.2.2.1 (fun h ↦ absurd h hl1) Set.mem_singleton_iff.mp
        have hu : u ∈ boardWords ({1, 2} : Set ℕ) (n - 1) := by
          have ht := hc.2.2.2; rwa [hl2, show n + 1 - 2 = n - 1 by omega] at ht
        have hsp := splitAtFirstTwo_spec u hu fun heq ↦
          w.2 (hw.trans (by rw [hl2, heq, dmDominoWord_def]))
        Sum.inr ⟨⟨(splitAtFirstTwo u).2.sum, by have := hsp.1; omega⟩,
          (fibToBoardWordEquiv (splitAtFirstTwo u).2.sum).symm ⟨(splitAtFirstTwo u).2, hsp.2.1⟩⟩
  left_inv x := by
    rcases x with ω | ⟨⟨t, ht⟩, τ⟩
    · dsimp only [Sum.elim_inl]; split_ifs with hl
      · exact congrArg Sum.inl ((fibToBoardWordEquiv n).symm_apply_apply ω)
      · exact absurd rfl hl
    · dsimp only [Sum.elim_inr]; split_ifs with hl
      · exact absurd hl (by decide)
      · let u := (fibToBoardWordEquiv (n - 1)
          (contractMiddleBlock (by omega : (n - 3 - t) + 3 + t = n) τ)).1
        have hsplit : splitAtFirstTwo u = (n - 3 - t, (fibToBoardWordEquiv t τ).1) := by
          rw [show u = _ from fibToBoardWordEquiv_contractMiddleBlock _ τ,
            splitAtFirstTwo_replicate_append]
        have hf : (splitAtFirstTwo u).2 = (fibToBoardWordEquiv t τ).1 := congrArg Prod.snd hsplit
        have hsum : (splitAtFirstTwo u).2.sum = t := by
          rw [hf]; exact (mem_boardWords.mp (fibToBoardWordEquiv t τ).2).1
        exact congrArg Sum.inr (Sigma.ext (Subtype.ext hsum)
          ((fibToBoardWordEquiv_symm_heq hsum hf _ (fibToBoardWordEquiv t τ).2).trans
            (heq_of_eq ((fibToBoardWordEquiv t).symm_apply_apply τ))))
  right_inv w := by
    rcases w with ⟨⟨w, hw⟩, hwne⟩; rcases w with _ | ⟨l, u⟩
    · have hs := (mem_boardWords.mp hw).1; simp at hs
    · dsimp only; split_ifs with hl1
      · subst hl1; refine Subtype.ext (Subtype.ext ?_); dsimp only [Sum.elim_inl]
        rw [Equiv.apply_symm_apply]
      · refine Subtype.ext (Subtype.ext ?_); dsimp only [Sum.elim_inr]
        have hl2 : l = 2 :=
          Or.elim (cons_mem_boardWords_iff.mp hw).2.2.1 (fun h ↦ absurd h hl1)
            Set.mem_singleton_iff.mp
        subst hl2
        have hu : u ∈ boardWords ({1, 2} : Set ℕ) (n - 1) := by
          have ht := (cons_mem_boardWords_iff.mp hw).2.2.2
          rwa [show n + 1 - 2 = n - 1 by omega] at ht
        have hsp := splitAtFirstTwo_spec u hu fun heq ↦
          hwne (congrArg (2 :: ·) heq |>.trans (dmDominoWord_def n).symm)
        have h1 := hsp.1
        rw [fibToBoardWordEquiv_contractMiddleBlock, Equiv.apply_symm_apply]
        dsimp only; rw [show n - 3 - (splitAtFirstTwo u).2.sum = (splitAtFirstTwo u).1 by omega,
          ← hsp.2.2]

/-- Word bijection `φ` from `Av_n(A₁)` to `{1, 2}`-board words of `[n + 1]` excluding
`d m^{n-1}`. -/
noncomputable def phiA1Equiv (n : ℕ) (hn : 1 ≤ n) :
    avA1 n ≃ {w : boardWords ({1, 2} : Set ℕ) (n + 1) // w.1 ≠ dmDominoWord n} :=
  (avA1DecompEquiv n).trans (avFibSumEquivBoardWordsNeDm n hn)

/-- Word bijection `φ` from `Av_n(A₂)` to `{1, 2}`-board words of `[n + 1]` excluding
`d m^{n-1}`. -/
noncomputable def phiA2Equiv (n : ℕ) (hn : 1 ≤ n) :
    avA2 n ≃ {w : boardWords ({1, 2} : Set ℕ) (n + 1) // w.1 ≠ dmDominoWord n} :=
  (avA2DecompEquiv n).trans (avFibSumEquivBoardWordsNeDm n hn)

private lemma phiEquiv_of_mem_avFib_aux {n : ℕ} (hn : 1 ≤ n) {S : Finset (Perm (Fin n))}
    (d : S ≃ avFib n ⊕ (Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1))
    {ω : Perm (Fin n)} (hω : ω ∈ avFib n) (hωS : ω ∈ S)
    (hinl : (d.symm (Sum.inl ⟨ω, hω⟩) : Perm (Fin n)) = ω) :
    ((d.trans (avFibSumEquivBoardWordsNeDm n hn) ⟨ω, hωS⟩).1.1) =
      1 :: (fibToBoardWordEquiv n ⟨ω, hω⟩).1 := by
  have heq : d ⟨ω, hωS⟩ = Sum.inl ⟨ω, hω⟩ :=
    d.symm.injective (Subtype.ext <| by rw [Equiv.symm_apply_apply]; exact hinl.symm)
  rw [Equiv.trans_apply, heq]; dsimp [avFibSumEquivBoardWordsNeDm]

private lemma phiEquiv_glue_aux {n m t : ℕ} (hn : 1 ≤ n) (h : m + 3 + t = n)
    {S : Finset (Perm (Fin n))} (d : S ≃ avFib n ⊕ (Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1))
    {x : Perm (Fin n)} (hx : x ∈ S) {τ : Perm (Fin t)} (hτ : τ ∈ avFib t)
    (hinr : (d.symm (Sum.inr ⟨⟨t, by omega⟩, ⟨τ, hτ⟩⟩) : Perm (Fin n)) = x) :
    ((d.trans (avFibSumEquivBoardWordsNeDm n hn) ⟨x, hx⟩).1.1) =
      2 :: (List.replicate m 1 ++ 2 :: (fibToBoardWordEquiv t ⟨τ, hτ⟩).1) := by
  have heq : d ⟨x, hx⟩ = Sum.inr ⟨⟨t, by omega⟩, ⟨τ, hτ⟩⟩ :=
    d.symm.injective (Subtype.ext <| by rw [Equiv.symm_apply_apply]; exact hinr.symm)
  rw [Equiv.trans_apply, heq]; dsimp [avFibSumEquivBoardWordsNeDm]
  rw [fibToBoardWordEquiv_contractMiddleBlock, show n - 3 - t = m by omega]

/-- Evaluation of `phiA1Equiv` on a Fibonacci permutation `ω ∈ avFib n`. -/
theorem phiA1Equiv_of_mem_avFib {n : ℕ} (hn : 1 ≤ n) {ω : Perm (Fin n)} (hω : ω ∈ avFib n)
    (hωA : ω ∈ avA1 n := avFib_subset_avA1 n hω) :
    (phiA1Equiv n hn ⟨ω, hωA⟩).1.1 = 1 :: (fibToBoardWordEquiv n ⟨ω, hω⟩).1 :=
  phiEquiv_of_mem_avFib_aux hn (avA1DecompEquiv n) hω hωA (avA1DecompEquiv_symm_inl n ⟨ω, hω⟩)

/-- Evaluation of `phiA1Equiv` on a glued permutation `glueA1Block h τ`. -/
theorem phiA1Equiv_glueA1Block {n m t : ℕ} (hn : 1 ≤ n) (h : m + 3 + t = n) {τ : Perm (Fin t)}
    (hτ : τ ∈ avFib t) (hmem : glueA1Block h τ ∈ avA1 n := (glueA1Block_mem_avA1_iff h τ).mpr hτ) :
    (phiA1Equiv n hn ⟨glueA1Block h τ, hmem⟩).1.1 =
      2 :: (List.replicate m 1 ++ 2 :: (fibToBoardWordEquiv t ⟨τ, hτ⟩).1) :=
  phiEquiv_glue_aux hn h (avA1DecompEquiv n) hmem hτ <| by
    rw [avA1DecompEquiv_symm_inr]; dsimp only
    have hm : n - 3 - t = m := by omega
    subst hm; rfl

/-- Evaluation of `phiA2Equiv` on a Fibonacci permutation `ω ∈ avFib n`. -/
theorem phiA2Equiv_of_mem_avFib {n : ℕ} (hn : 1 ≤ n) {ω : Perm (Fin n)} (hω : ω ∈ avFib n)
    (hωA : ω ∈ avA2 n := avFib_subset_avA2 n hω) :
    (phiA2Equiv n hn ⟨ω, hωA⟩).1.1 = 1 :: (fibToBoardWordEquiv n ⟨ω, hω⟩).1 :=
  phiEquiv_of_mem_avFib_aux hn (avA2DecompEquiv n) hω hωA (avA2DecompEquiv_symm_inl n ⟨ω, hω⟩)

/-- Evaluation of `phiA2Equiv` on a glued permutation `glueA2Block h τ`. -/
theorem phiA2Equiv_glueA2Block {n m t : ℕ} (hn : 1 ≤ n) (h : m + 3 + t = n) {τ : Perm (Fin t)}
    (hτ : τ ∈ avFib t) (hmem : glueA2Block h τ ∈ avA2 n := (glueA2Block_mem_avA2_iff h τ).mpr hτ) :
    (phiA2Equiv n hn ⟨glueA2Block h τ, hmem⟩).1.1 =
      2 :: (List.replicate m 1 ++ 2 :: (fibToBoardWordEquiv t ⟨τ, hτ⟩).1) :=
  phiEquiv_glue_aux hn h (avA2DecompEquiv n) hmem hτ <| by
    rw [avA2DecompEquiv_symm_inr]; dsimp only
    have hm : n - 3 - t = m := by omega
    subst hm; rfl

/-- Inverse formula for `phiA1Equiv` on words starting with a monomino `1`. -/
theorem phiA1Equiv_symm_cons_one {n : ℕ} (hn : 1 ≤ n) {u : List ℕ}
    (hu : u ∈ boardWords ({1, 2} : Set ℕ) n)
    (hw : 1 :: u ∈ boardWords ({1, 2} : Set ℕ) (n + 1) :=
      cons_mem_boardWords_iff.mpr ⟨le_rfl, by omega, by simp, hu⟩)
    (hne : 1 :: u ≠ dmDominoWord n := by simp [dmDominoWord_def]) :
    ((phiA1Equiv n hn).symm ⟨⟨1 :: u, hw⟩, hne⟩).1 = ((fibToBoardWordEquiv n).symm ⟨u, hu⟩).1 :=
  symm_val_eq_of_apply (phiA1Equiv n hn)
    (avFib_subset_avA1 n ((fibToBoardWordEquiv n).symm ⟨u, hu⟩).2) <| Subtype.ext <| Subtype.ext <|
      by rw [phiA1Equiv_of_mem_avFib hn ((fibToBoardWordEquiv n).symm ⟨u, hu⟩).2,
        Equiv.apply_symm_apply]

/-- Inverse formula for `phiA1Equiv` on words starting with `2 :: (replicate m 1 ++ 2 :: s)`. -/
theorem phiA1Equiv_symm_replicate_cons_two {n m t : ℕ} (hn : 1 ≤ n) (h : m + 3 + t = n)
    {s : List ℕ} (hs : s ∈ boardWords ({1, 2} : Set ℕ) t)
    (hw : 2 :: (List.replicate m 1 ++ 2 :: s) ∈ boardWords ({1, 2} : Set ℕ) (n + 1) :=
      cons_two_replicate_cons_two_mem h hs)
    (hne : 2 :: (List.replicate m 1 ++ 2 :: s) ≠ dmDominoWord n :=
      cons_two_replicate_cons_two_ne_dm n m s) :
    ((phiA1Equiv n hn).symm ⟨⟨2 :: (List.replicate m 1 ++ 2 :: s), hw⟩, hne⟩).1 =
      glueA1Block h ((fibToBoardWordEquiv t).symm ⟨s, hs⟩).1 :=
  symm_val_eq_of_apply (phiA1Equiv n hn)
    ((glueA1Block_mem_avA1_iff h _).mpr ((fibToBoardWordEquiv t).symm ⟨s, hs⟩).2) <|
    Subtype.ext <| Subtype.ext <| by
      rw [phiA1Equiv_glueA1Block hn h ((fibToBoardWordEquiv t).symm ⟨s, hs⟩).2,
        Equiv.apply_symm_apply]

/-- Inverse formula for `phiA2Equiv` on words starting with a monomino `1`. -/
theorem phiA2Equiv_symm_cons_one {n : ℕ} (hn : 1 ≤ n) {u : List ℕ}
    (hu : u ∈ boardWords ({1, 2} : Set ℕ) n)
    (hw : 1 :: u ∈ boardWords ({1, 2} : Set ℕ) (n + 1) :=
      cons_mem_boardWords_iff.mpr ⟨le_rfl, by omega, by simp, hu⟩)
    (hne : 1 :: u ≠ dmDominoWord n := by simp [dmDominoWord_def]) :
    ((phiA2Equiv n hn).symm ⟨⟨1 :: u, hw⟩, hne⟩).1 = ((fibToBoardWordEquiv n).symm ⟨u, hu⟩).1 :=
  symm_val_eq_of_apply (phiA2Equiv n hn)
    (avFib_subset_avA2 n ((fibToBoardWordEquiv n).symm ⟨u, hu⟩).2) <| Subtype.ext <| Subtype.ext <|
      by rw [phiA2Equiv_of_mem_avFib hn ((fibToBoardWordEquiv n).symm ⟨u, hu⟩).2,
        Equiv.apply_symm_apply]

/-- Inverse formula for `phiA2Equiv` on words starting with `2 :: (replicate m 1 ++ 2 :: s)`. -/
theorem phiA2Equiv_symm_replicate_cons_two {n m t : ℕ} (hn : 1 ≤ n) (h : m + 3 + t = n)
    {s : List ℕ} (hs : s ∈ boardWords ({1, 2} : Set ℕ) t)
    (hw : 2 :: (List.replicate m 1 ++ 2 :: s) ∈ boardWords ({1, 2} : Set ℕ) (n + 1) :=
      cons_two_replicate_cons_two_mem h hs)
    (hne : 2 :: (List.replicate m 1 ++ 2 :: s) ≠ dmDominoWord n :=
      cons_two_replicate_cons_two_ne_dm n m s) :
    ((phiA2Equiv n hn).symm ⟨⟨2 :: (List.replicate m 1 ++ 2 :: s), hw⟩, hne⟩).1 =
      glueA2Block h ((fibToBoardWordEquiv t).symm ⟨s, hs⟩).1 :=
  symm_val_eq_of_apply (phiA2Equiv n hn)
    ((glueA2Block_mem_avA2_iff h _).mpr ((fibToBoardWordEquiv t).symm ⟨s, hs⟩).2) <|
    Subtype.ext <| Subtype.ext <| by
      rw [phiA2Equiv_glueA2Block hn h ((fibToBoardWordEquiv t).symm ⟨s, hs⟩).2,
        Equiv.apply_symm_apply]

/-- Tiling bijection `φ` from `Av_n(A₁)` to `{1, 2}`-board tilings of `[n + 1]` excluding
`dmDominoTiling n`. -/
noncomputable def phiA1TilingEquiv (n : ℕ) (hn : 1 ≤ n) :
    avA1 n ≃ {T : boardTilings ({1, 2} : Set ℕ) (n + 1) // T.1 ≠ dmDominoTiling n} :=
  (phiA1Equiv n hn).trans (boardWordsOneTwoNeEquivTilingsNe (n + 1) (dmDominoWord n)
    (dmDominoWord_mem_boardWords hn) (dmDominoTiling n) (dmDominoTiling_def n))

/-- Tiling bijection `φ` from `Av_n(A₂)` to `{1, 2}`-board tilings of `[n + 1]` excluding
`dmDominoTiling n`. -/
noncomputable def phiA2TilingEquiv (n : ℕ) (hn : 1 ≤ n) :
    avA2 n ≃ {T : boardTilings ({1, 2} : Set ℕ) (n + 1) // T.1 ≠ dmDominoTiling n} :=
  (phiA2Equiv n hn).trans (boardWordsOneTwoNeEquivTilingsNe (n + 1) (dmDominoWord n)
    (dmDominoWord_mem_boardWords hn) (dmDominoTiling n) (dmDominoTiling_def n))

theorem coe_phiA1TilingEquiv_apply (n : ℕ) (hn : 1 ≤ n) (ω : avA1 n) :
    ((phiA1TilingEquiv n hn ω).1 : Finpartition (Finset.Icc 1 (n + 1))) =
      Finpartition.boardTilingOfWord (n + 1) (phiA1Equiv n hn ω).1.1 := by
  rw [phiA1TilingEquiv, Equiv.trans_apply]; exact coe_boardWordsNeEquivTilingsNe_apply _

theorem coe_phiA2TilingEquiv_apply (n : ℕ) (hn : 1 ≤ n) (ω : avA2 n) :
    ((phiA2TilingEquiv n hn ω).1 : Finpartition (Finset.Icc 1 (n + 1))) =
      Finpartition.boardTilingOfWord (n + 1) (phiA2Equiv n hn ω).1.1 := by
  rw [phiA2TilingEquiv, Equiv.trans_apply]; exact coe_boardWordsNeEquivTilingsNe_apply _

/-- Concrete `φ` example: `φ(214356) = [1, 2, 2, 1, 1]` (`mddmm`). -/
theorem phiA1Equiv_example_214356 :
    ∃ hmem : permOfList [2, 1, 4, 3, 5, 6] (by decide) (by decide) (by decide) ∈ avA1 6,
      (phiA1Equiv 6 (by decide)
        ⟨permOfList [2, 1, 4, 3, 5, 6] (by decide) (by decide) (by decide), hmem⟩).1.1 =
        [1, 2, 2, 1, 1] := by
  have hu : ([2, 2, 1, 1] : List ℕ) ∈ boardWords ({1, 2} : Set ℕ) 6 :=
    mem_boardWords.mpr ⟨rfl, by simp⟩
  exact example_word_of_symm (phiA1Equiv 6 (by decide)) [1, 2, 2, 1, 1]
    (cons_mem_boardWords_iff.mpr ⟨le_rfl, by omega, by simp, hu⟩) (by simp [dmDominoWord_def])
    (permOfList [2, 1, 4, 3, 5, 6] (by decide) (by decide) (by decide)) <| by
    rw [phiA1Equiv_symm_cons_one (by decide) hu]
    simp only [fibToBoardWordEquiv_symm_cons_two, fibToBoardWordEquiv_symm_cons_one,
      fibToBoardWordEquiv_symm_zero_add_one]
    ext i; rw [val_permOfList]
    fin_cases i <;> simp only [val_castPerm, Fin.cast_mk, val_permDirectSum] <;> decide

/-- Concrete `φ` example: `φ(143265) = [2, 1, 2, 2]` (`dmdd`). -/
theorem phiA1Equiv_example_143265 :
    ∃ hmem : permOfList [1, 4, 3, 2, 6, 5] (by decide) (by decide) (by decide) ∈ avA1 6,
      (phiA1Equiv 6 (by decide)
        ⟨permOfList [1, 4, 3, 2, 6, 5] (by decide) (by decide) (by decide), hmem⟩).1.1 =
        [2, 1, 2, 2] :=
  example_word_of_symm (phiA1Equiv 6 (by decide)) [2, 1, 2, 2]
    (mem_boardWords.mpr ⟨rfl, by simp⟩) (by decide)
    (permOfList [1, 4, 3, 2, 6, 5] (by decide) (by decide) (by decide)) <| by
    simpa using (phiA1Equiv_symm_replicate_cons_two (n := 6) (m := 1) (t := 2) (by decide) rfl
      (mem_boardWords.mpr ⟨rfl, by simp⟩)).trans (by
      simp only [fibToBoardWordEquiv_symm_cons_two, fibToBoardWordEquiv_symm_zero, glueA1Block_def]
      ext i; rw [val_permOfList]
      fin_cases i <;>
        simp only [val_castPerm, Fin.cast_mk, val_permDirectSum, val_perm321Block] <;> decide)

/-- Tiling-bijection enumeration of `Av_n(A₁)`: `|Av_n(A₁)| = F_{n+1} - 1` for `n ≥ 1`. -/
theorem card_avA1_of_tiling {n : ℕ} (hn : 1 ≤ n) : (avA1 n).card = fibSeq (n + 1) - 1 :=
  card_of_tiling_ne (dmDominoTiling_mem_boardTilings hn) (phiA1TilingEquiv n hn)

/-- Tiling-bijection enumeration of `Av_n(A₂)`: `|Av_n(A₂)| = F_{n+1} - 1` for `n ≥ 1`. -/
theorem card_avA2_of_tiling {n : ℕ} (hn : 1 ≤ n) : (avA2 n).card = fibSeq (n + 1) - 1 :=
  card_of_tiling_ne (dmDominoTiling_mem_boardTilings hn) (phiA2TilingEquiv n hn)

end PhiBijection

/-! ### 4. Proof 2 of Theorem 2.7: Tiling bijection `ρ` -/

section RhoBijection

/-- The excluded all-monomino word `m^{n+1} = [1, ..., 1]` of sum `n + 1`. -/
def allMonominoWord (n : ℕ) : List ℕ := List.replicate (n + 1) 1

theorem allMonominoWord_def (n : ℕ) : allMonominoWord n = List.replicate (n + 1) 1 := by rfl

theorem allMonominoWord_mem_boardWords (n : ℕ) :
    allMonominoWord n ∈ boardWords ({1, 2} : Set ℕ) (n + 1) := by
  rw [allMonominoWord_def, mem_boardWords]
  refine ⟨by simp, fun l hl ↦ ?_⟩
  rcases List.eq_of_mem_replicate hl with rfl; exact ⟨le_rfl, by simp⟩

/-- The excluded all-monomino board tiling of `[n + 1]`. -/
def allMonominoTiling (n : ℕ) : Finpartition (Finset.Icc 1 (n + 1)) :=
  Finpartition.boardTilingOfWord (n + 1) (allMonominoWord n)

theorem allMonominoTiling_def (n : ℕ) :
    allMonominoTiling n = Finpartition.boardTilingOfWord (n + 1) (allMonominoWord n) := by rfl

theorem allMonominoTiling_mem_boardTilings (n : ℕ) :
    allMonominoTiling n ∈ boardTilings ({1, 2} : Set ℕ) (n + 1) :=
  boardTilingOfWord_mem_boardTilings (allMonominoWord_mem_boardWords n)

theorem wordOfBoardTiling_allMonominoTiling (n : ℕ) :
    wordOfBoardTiling (allMonominoTiling n) = allMonominoWord n :=
  wordOfBoardTiling_boardTilingOfWord (allMonominoWord_mem_boardWords n)

theorem replicate_cons_two_mem {n m t : ℕ} (h : m + 1 + t = n) {s : List ℕ}
    (hs : s ∈ boardWords ({1, 2} : Set ℕ) t) :
    List.replicate m 1 ++ 2 :: s ∈ boardWords ({1, 2} : Set ℕ) (n + 1) := by
  simpa [show m + 2 + t = n + 1 by omega]
    using replicate_one_append_cons_two_mem_boardWords (m := m) hs

theorem replicate_cons_two_ne_mono (n m : ℕ) (s : List ℕ) :
    List.replicate m 1 ++ 2 :: s ≠ allMonominoWord n := fun heq ↦ by
  have hmem : (2 : ℕ) ∈ List.replicate (n + 1) 1 := by rw [← allMonominoWord_def, ← heq]; simp
  simp at hmem

private noncomputable def minPosEquivBoardWordsNeMono (n : ℕ) :
    (Σ m : Fin n, avFib (n - 1 - m.val)) ≃
      {w : boardWords ({1, 2} : Set ℕ) (n + 1) // w.1 ≠ allMonominoWord n} where
  toFun p :=
    ⟨⟨List.replicate p.1.val 1 ++ 2 :: (fibToBoardWordEquiv (n - 1 - p.1.val) p.2).1,
      have := p.1.isLt
      replicate_cons_two_mem (by omega) (fibToBoardWordEquiv (n - 1 - p.1.val) p.2).2⟩,
      replicate_cons_two_ne_mono n p.1.val _⟩
  invFun w :=
    have hsp := splitAtFirstTwo_spec w.1.1 w.1.2 (by simpa [allMonominoWord_def] using w.2)
    ⟨⟨(splitAtFirstTwo w.1.1).1, by have := hsp.1; omega⟩,
      (fibToBoardWordEquiv (n - 1 - (splitAtFirstTwo w.1.1).1)).symm
        ⟨(splitAtFirstTwo w.1.1).2, by
          have h1 := hsp.1; have hmem := hsp.2.1
          rwa [show n - 1 - (splitAtFirstTwo w.1.1).1 = (splitAtFirstTwo w.1.1).2.sum by omega]⟩⟩
  left_inv p := by
    rcases p with ⟨⟨m, hm⟩, σ⟩; dsimp only
    have hsp := splitAtFirstTwo_replicate_append m (fibToBoardWordEquiv (n - 1 - m) σ).1
    exact Sigma.ext (Fin.ext (congrArg Prod.fst hsp))
      ((fibToBoardWordEquiv_symm_heq (by rw [congrArg Prod.fst hsp]) (congrArg Prod.snd hsp) _
        (fibToBoardWordEquiv (n - 1 - m) σ).2).trans
        (heq_of_eq ((fibToBoardWordEquiv (n - 1 - m)).symm_apply_apply σ)))
  right_inv w := by
    rcases w with ⟨⟨w, hw⟩, hne⟩; refine Subtype.ext (Subtype.ext ?_); dsimp only
    have hsp := splitAtFirstTwo_spec w hw (by simpa [allMonominoWord_def] using hne)
    rw [Equiv.apply_symm_apply]; exact hsp.2.2.symm

/-- Word bijection `ρ` from `Av_n(B₁)` to `{1, 2}`-board words of `[n + 1]` excluding
`m^{n+1}`. -/
noncomputable def rhoB1Equiv (n : ℕ) (hn : 1 ≤ n) :
    avB1 n ≃ {w : boardWords ({1, 2} : Set ℕ) (n + 1) // w.1 ≠ allMonominoWord n} :=
  (avB1MinPosEquiv hn).trans (minPosEquivBoardWordsNeMono n)

/-- Word bijection `ρ` from `Av_n(B₂)` to `{1, 2}`-board words of `[n + 1]` excluding
`m^{n+1}`. -/
noncomputable def rhoB2Equiv (n : ℕ) (hn : 1 ≤ n) :
    avB2 n ≃ {w : boardWords ({1, 2} : Set ℕ) (n + 1) // w.1 ≠ allMonominoWord n} :=
  (avB2MinPosEquiv hn).trans (minPosEquivBoardWordsNeMono n)

private lemma rhoEquiv_glue_aux {n m t : ℕ} (h : m + 1 + t = n) {S : Finset (Perm (Fin n))}
    (d : S ≃ Σ k : Fin n, avFib (n - 1 - k.val)) {x : Perm (Fin n)} (hx : x ∈ S)
    {σ : Perm (Fin t)} (hσ : σ ∈ avFib t)
    (hsymm : (d.symm ⟨⟨m, by omega⟩, ⟨castPerm (by omega : t = n - 1 - m) σ,
      (castPerm_mem_avFib_iff _ _).mpr hσ⟩⟩ : Perm (Fin n)) = x) :
    ((d.trans (minPosEquivBoardWordsNeMono n) ⟨x, hx⟩).1.1) =
      List.replicate m 1 ++ 2 :: (fibToBoardWordEquiv t ⟨σ, hσ⟩).1 := by
  have heq : d ⟨x, hx⟩ = ⟨⟨m, by omega⟩, ⟨castPerm (by omega : t = n - 1 - m) σ,
      (castPerm_mem_avFib_iff _ _).mpr hσ⟩⟩ :=
    d.symm.injective (Subtype.ext <| by rw [Equiv.symm_apply_apply]; exact hsymm.symm)
  rw [Equiv.trans_apply, heq]; dsimp [minPosEquivBoardWordsNeMono]
  exact congrArg (List.replicate m 1 ++ 2 :: ·) (fibToBoardWordEquiv_castPerm _ hσ)

/-- Evaluation of `rhoB1Equiv` on `glueB1Block h σ`. -/
theorem rhoB1Equiv_glueB1Block {n m t : ℕ} (hn : 1 ≤ n) (h : m + 1 + t = n) {σ : Perm (Fin t)}
    (hσ : σ ∈ avFib t) (hmem : glueB1Block h σ ∈ avB1 n := (glueB1Block_mem_avB1_iff h σ).mpr hσ) :
    (rhoB1Equiv n hn ⟨glueB1Block h σ, hmem⟩).1.1 =
      List.replicate m 1 ++ 2 :: (fibToBoardWordEquiv t ⟨σ, hσ⟩).1 :=
  rhoEquiv_glue_aux h (avB1MinPosEquiv hn) hmem hσ <| by
    rw [avB1MinPosEquiv_symm_apply]; dsimp only
    have ht : t = n - 1 - m := by omega
    subst ht; exact congrArg (fun x ↦ glueB1Block h x) (castPerm_rfl σ)

/-- Evaluation of `rhoB2Equiv` on `glueB2Block h σ`. -/
theorem rhoB2Equiv_glueB2Block {n m t : ℕ} (hn : 1 ≤ n) (h : m + 1 + t = n) {σ : Perm (Fin t)}
    (hσ : σ ∈ avFib t) (hmem : glueB2Block h σ ∈ avB2 n := (glueB2Block_mem_avB2_iff h σ).mpr hσ) :
    (rhoB2Equiv n hn ⟨glueB2Block h σ, hmem⟩).1.1 =
      List.replicate m 1 ++ 2 :: (fibToBoardWordEquiv t ⟨σ, hσ⟩).1 :=
  rhoEquiv_glue_aux h (avB2MinPosEquiv hn) hmem hσ <| by
    rw [avB2MinPosEquiv_symm_apply]; dsimp only
    have ht : t = n - 1 - m := by omega
    subst ht; exact congrArg (fun x ↦ glueB2Block h x) (castPerm_rfl σ)

/-- Inverse formula for `rhoB1Equiv` on words `List.replicate m 1 ++ 2 :: s`. -/
theorem rhoB1Equiv_symm_replicate_cons_two {n m t : ℕ} (hn : 1 ≤ n) (h : m + 1 + t = n)
    {s : List ℕ} (hs : s ∈ boardWords ({1, 2} : Set ℕ) t)
    (hw : List.replicate m 1 ++ 2 :: s ∈ boardWords ({1, 2} : Set ℕ) (n + 1) :=
      replicate_cons_two_mem h hs)
    (hne : List.replicate m 1 ++ 2 :: s ≠ allMonominoWord n :=
      replicate_cons_two_ne_mono n m s) :
    ((rhoB1Equiv n hn).symm ⟨⟨List.replicate m 1 ++ 2 :: s, hw⟩, hne⟩).1 =
      glueB1Block h ((fibToBoardWordEquiv t).symm ⟨s, hs⟩).1 :=
  symm_val_eq_of_apply (rhoB1Equiv n hn)
    ((glueB1Block_mem_avB1_iff h _).mpr ((fibToBoardWordEquiv t).symm ⟨s, hs⟩).2) <|
    Subtype.ext <| Subtype.ext <| by
      rw [rhoB1Equiv_glueB1Block hn h ((fibToBoardWordEquiv t).symm ⟨s, hs⟩).2,
        Equiv.apply_symm_apply]

/-- Inverse formula for `rhoB2Equiv` on words `List.replicate m 1 ++ 2 :: s`. -/
theorem rhoB2Equiv_symm_replicate_cons_two {n m t : ℕ} (hn : 1 ≤ n) (h : m + 1 + t = n)
    {s : List ℕ} (hs : s ∈ boardWords ({1, 2} : Set ℕ) t)
    (hw : List.replicate m 1 ++ 2 :: s ∈ boardWords ({1, 2} : Set ℕ) (n + 1) :=
      replicate_cons_two_mem h hs)
    (hne : List.replicate m 1 ++ 2 :: s ≠ allMonominoWord n :=
      replicate_cons_two_ne_mono n m s) :
    ((rhoB2Equiv n hn).symm ⟨⟨List.replicate m 1 ++ 2 :: s, hw⟩, hne⟩).1 =
      glueB2Block h ((fibToBoardWordEquiv t).symm ⟨s, hs⟩).1 :=
  symm_val_eq_of_apply (rhoB2Equiv n hn)
    ((glueB2Block_mem_avB2_iff h _).mpr ((fibToBoardWordEquiv t).symm ⟨s, hs⟩).2) <|
    Subtype.ext <| Subtype.ext <| by
      rw [rhoB2Equiv_glueB2Block hn h ((fibToBoardWordEquiv t).symm ⟨s, hs⟩).2,
        Equiv.apply_symm_apply]

/-- Tiling bijection `ρ` from `Av_n(B₁)` to `{1, 2}`-board tilings of `[n + 1]` excluding
`allMonominoTiling n`. -/
noncomputable def rhoB1TilingEquiv (n : ℕ) (hn : 1 ≤ n) :
    avB1 n ≃ {T : boardTilings ({1, 2} : Set ℕ) (n + 1) // T.1 ≠ allMonominoTiling n} :=
  (rhoB1Equiv n hn).trans (boardWordsOneTwoNeEquivTilingsNe (n + 1) (allMonominoWord n)
    (allMonominoWord_mem_boardWords n) (allMonominoTiling n) (allMonominoTiling_def n))

/-- Tiling bijection `ρ` from `Av_n(B₂)` to `{1, 2}`-board tilings of `[n + 1]` excluding
`allMonominoTiling n`. -/
noncomputable def rhoB2TilingEquiv (n : ℕ) (hn : 1 ≤ n) :
    avB2 n ≃ {T : boardTilings ({1, 2} : Set ℕ) (n + 1) // T.1 ≠ allMonominoTiling n} :=
  (rhoB2Equiv n hn).trans (boardWordsOneTwoNeEquivTilingsNe (n + 1) (allMonominoWord n)
    (allMonominoWord_mem_boardWords n) (allMonominoTiling n) (allMonominoTiling_def n))

theorem coe_rhoB1TilingEquiv_apply (n : ℕ) (hn : 1 ≤ n) (ω : avB1 n) :
    ((rhoB1TilingEquiv n hn ω).1 : Finpartition (Finset.Icc 1 (n + 1))) =
      Finpartition.boardTilingOfWord (n + 1) (rhoB1Equiv n hn ω).1.1 := by
  rw [rhoB1TilingEquiv, Equiv.trans_apply]; exact coe_boardWordsNeEquivTilingsNe_apply _

theorem coe_rhoB2TilingEquiv_apply (n : ℕ) (hn : 1 ≤ n) (ω : avB2 n) :
    ((rhoB2TilingEquiv n hn ω).1 : Finpartition (Finset.Icc 1 (n + 1))) =
      Finpartition.boardTilingOfWord (n + 1) (rhoB2Equiv n hn ω).1.1 := by
  rw [rhoB2TilingEquiv, Equiv.trans_apply]; exact coe_boardWordsNeEquivTilingsNe_apply _

/-- Concrete `ρ₁` example: `ρ₁(3215467) = [1, 1, 2, 2, 1, 1]` (`mmddmm`). -/
theorem rhoB1Equiv_example_3215467 :
    ∃ hmem : permOfList [3, 2, 1, 5, 4, 6, 7] (by decide) (by decide) (by decide) ∈ avB1 7,
      (rhoB1Equiv 7 (by decide)
        ⟨permOfList [3, 2, 1, 5, 4, 6, 7] (by decide) (by decide) (by decide), hmem⟩).1.1 =
        [1, 1, 2, 2, 1, 1] :=
  example_word_of_symm (rhoB1Equiv 7 (by decide)) [1, 1, 2, 2, 1, 1]
    (mem_boardWords.mpr ⟨rfl, by simp⟩) (by decide)
    (permOfList [3, 2, 1, 5, 4, 6, 7] (by decide) (by decide) (by decide)) <| by
    simpa using (rhoB1Equiv_symm_replicate_cons_two (n := 7) (m := 2) (t := 4) (by decide) rfl
      (mem_boardWords.mpr ⟨rfl, by simp⟩)).trans (by
      simp only [fibToBoardWordEquiv_symm_cons_two, fibToBoardWordEquiv_symm_cons_one,
        fibToBoardWordEquiv_symm_zero_add_one, glueB1Block_def]
      ext i; rw [val_permOfList]
      fin_cases i <;>
        simp only [val_castPerm, Fin.cast_mk, val_permDirectSum, val_permSkewSum] <;> decide)

/-- Concrete `ρ₁` example: `ρ₁(1235476) = [2, 1, 1, 2, 2]` (`dmmdd`). -/
theorem rhoB1Equiv_example_1235476 :
    ∃ hmem : permOfList [1, 2, 3, 5, 4, 7, 6] (by decide) (by decide) (by decide) ∈ avB1 7,
      (rhoB1Equiv 7 (by decide)
        ⟨permOfList [1, 2, 3, 5, 4, 7, 6] (by decide) (by decide) (by decide), hmem⟩).1.1 =
        [2, 1, 1, 2, 2] :=
  example_word_of_symm (rhoB1Equiv 7 (by decide)) [2, 1, 1, 2, 2]
    (mem_boardWords.mpr ⟨rfl, by simp⟩) (by decide)
    (permOfList [1, 2, 3, 5, 4, 7, 6] (by decide) (by decide) (by decide)) <| by
    simpa using (rhoB1Equiv_symm_replicate_cons_two (n := 7) (m := 0) (t := 6) (by decide) rfl
      (mem_boardWords.mpr ⟨rfl, by simp⟩)).trans (by
      simp only [fibToBoardWordEquiv_symm_cons_one, fibToBoardWordEquiv_symm_cons_two,
        fibToBoardWordEquiv_symm_zero, glueB1Block_def]
      ext i; rw [val_permOfList]
      fin_cases i <;>
        simp only [val_castPerm, Fin.cast_mk, val_permDirectSum, val_permSkewSum] <;> decide)

/-- Concrete `ρ₂` example: `ρ₂(1235476) = [2, 1, 1, 2, 2]` (`dmmdd`). -/
theorem rhoB2Equiv_example_1235476 :
    ∃ hmem : permOfList [1, 2, 3, 5, 4, 7, 6] (by decide) (by decide) (by decide) ∈ avB2 7,
      (rhoB2Equiv 7 (by decide)
        ⟨permOfList [1, 2, 3, 5, 4, 7, 6] (by decide) (by decide) (by decide), hmem⟩).1.1 =
        [2, 1, 1, 2, 2] :=
  example_word_of_symm (rhoB2Equiv 7 (by decide)) [2, 1, 1, 2, 2]
    (mem_boardWords.mpr ⟨rfl, by simp⟩) (by decide)
    (permOfList [1, 2, 3, 5, 4, 7, 6] (by decide) (by decide) (by decide)) <| by
    simpa using (rhoB2Equiv_symm_replicate_cons_two (n := 7) (m := 0) (t := 6) (by decide) rfl
      (mem_boardWords.mpr ⟨rfl, by simp⟩)).trans (by
      simp only [fibToBoardWordEquiv_symm_cons_one, fibToBoardWordEquiv_symm_cons_two,
        fibToBoardWordEquiv_symm_zero, glueB2Block_def]
      ext i; rw [val_permOfList]
      fin_cases i <;>
        simp only [val_castPerm, Fin.cast_mk, val_permDirectSum, val_permSkewSum] <;> decide)

/-- Tiling-bijection enumeration of `Av_n(B₁)`: `|Av_n(B₁)| = F_{n+1} - 1` for `n ≥ 1`. -/
theorem card_avB1_of_tiling {n : ℕ} (hn : 1 ≤ n) : (avB1 n).card = fibSeq (n + 1) - 1 :=
  card_of_tiling_ne (allMonominoTiling_mem_boardTilings n) (rhoB1TilingEquiv n hn)

/-- Tiling-bijection enumeration of `Av_n(B₂)`: `|Av_n(B₂)| = F_{n+1} - 1` for `n ≥ 1`. -/
theorem card_avB2_of_tiling {n : ℕ} (hn : 1 ≤ n) : (avB2 n).card = fibSeq (n + 1) - 1 :=
  card_of_tiling_ne (allMonominoTiling_mem_boardTilings n) (rhoB2TilingEquiv n hn)

end RhoBijection

end Papers.arxiv_2203_11416
