module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomislav Došlić, Luka Podrug, "Tilings of a Honeycomb Strip and Higher Order Fibonacci Numbers",
arXiv:2203.11761 (v1), https://arxiv.org/abs/2203.11761. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_11761.TribonacciEnumeration

/-!
# Combinatorial Identities Involving Tribonacci, Narayana, Padovan, and Fibonacci Numbers

Formalization of Section 6 of Došlić and Podrug (`arXiv:2203.11761v1`), proving five identities
for the tribonacci numbers $T_n$ via explicit bijections and decompositions on tribonacci tilings
of the honeycomb strip $H_n$.

## Main declarations

* `triTilingsSumEquivDouble`, `totalTriTilingCount_add_four_add`,
  `totalTriTilingCount_sub_two_add_sub_six`, `tribonacci_add_four_add`, `tribonacci_add_sub_four`:
  bijection $\mathcal{G}_{n-2} \dot\cup \mathcal{G}_{n-6} \simeq \mathcal{G}_{n-3} \times \{0, 1\}$
  and identity $T_n + T_{n-4} = 2 T_{n-1}$ for `4 ≤ n`.
* `totalTriTilingCount_add`, `tribonacci_add_of_one_le`: breakability decomposition of $g_{a+b}$
  and convolution identity $T_{m+n} = T_m T_n + T_{m+1} T_{n+1} + T_{m-1} T_n + T_m T_{n-1}$ for
  `1 ≤ m`, `1 ≤ n`.
* `tribonacci_add_two_sub_fib`, `tribonacci_add_two_eq_fib_add_sum`,
  `tribonacci_add_two_eq_sum_intTribonacci`: leftmost-trimer decomposition and Frontczak's
  identity $T_{n+2} = \sum_{k=0}^{n+1} F_k T_{n-k}$ (both on `ℕ` and bilaterally on `ℤ`).
* `tribonacci_add_two_sub_narayanaCow`, `tribonacci_add_two_eq_sum_narayanaCow`: leftmost-dimer
  decomposition and identity $T_{n+2} = \sum_{k=0}^n N_k T_{n-k} + N_n$.
* `tribonacci_add_two_sub_padovan`, `tribonacci_add_two_eq_sum_padovan`: leftmost-monomer
  decomposition and identity $T_{n+2} = \sum_{k=1}^n P_{k+2} T_{n-k+2} + P_{n+3}$.

## Source correspondence

Source: Tomislav Došlić, Luka Podrug, *Tilings of a Honeycomb Strip and Higher Order Fibonacci
Numbers*, arXiv:2203.11761v1, Section 6 (lines 1600–1738):
* Lines 1605–1642: `triTilingsSumEquivDouble`, `totalTriTilingCount_add_four_add`,
  `totalTriTilingCount_sub_two_add_sub_six`, `tribonacci_add_four_add`, `tribonacci_add_sub_four`.
* Lines 1654–1672: `totalTriTilingCount_add`, `tribonacci_add_of_one_le`.
* Lines 1676–1699: `tribonacci_add_two_sub_fib`, `tribonacci_add_two_eq_fib_add_sum`,
  `tribonacci_add_two_eq_sum_intTribonacci`.
* Lines 1701–1719: `tribonacci_add_two_sub_narayanaCow`, `tribonacci_add_two_eq_sum_narayanaCow`.
* Lines 1720–1737: `tribonacci_add_two_sub_padovan`, `tribonacci_add_two_eq_sum_padovan`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_11761

open Finset

/-! ### 1. Word-Level Infrastructure for Tribonacci Tilings -/

private abbrev TriTilingSet (n : ℕ) :=
  {T : Finpartition (Finset.Icc 1 n) // IsTriTiling T}

private abbrev TriWordSet (n : ℕ) :=
  {L : List TriBlock // (L.map TriBlock.length).sum = n}

@[instance_reducible]
private noncomputable def fintypeTriWordSet (n : ℕ) : Fintype (TriWordSet n) :=
  Fintype.ofEquiv (TriTilingSet n) (triTilingsEquivWord n)

private lemma card_triTilingSet (n : ℕ) :
    Fintype.card (TriTilingSet n) = totalTriTilingCount n := by
  rw [totalTriTilingCount_def, triTilings_def, Fintype.card_subtype]

private lemma card_triWordSet (n : ℕ) :
    @Fintype.card (TriWordSet n) (fintypeTriWordSet n) = totalTriTilingCount n := by
  let _ := fintypeTriWordSet n
  rw [Fintype.card_congr (triTilingsEquivWord n).symm, card_triTilingSet]

private lemma word_last_decomp {n : ℕ} (hn : 1 ≤ n) (L : List TriBlock)
    (hL : (L.map TriBlock.length).sum = n) :
    ∃ (L' : List TriBlock) (b : TriBlock), L = L' ++ [b] ∧
      (L'.map TriBlock.length).sum + b.length = n := by
  rcases List.eq_nil_or_concat L with rfl | ⟨L', b, rfl⟩
  · simp at hL; omega
  · rw [List.concat_eq_append] at hL ⊢
    refine ⟨L', b, rfl, ?_⟩
    simpa [List.map_append, List.sum_append] using hL

private lemma sum_length_append_singleton (L : List TriBlock) (b : TriBlock) :
    ((L ++ [b]).map TriBlock.length).sum = (L.map TriBlock.length).sum + b.length := by
  simp [List.map_append, List.sum_append]

/-! ### 2. Bijection $\mathcal{G}_{n-2} \dot\cup \mathcal{G}_{n-6} \simeq
\mathcal{G}_{n-3} \times \{0, 1\}$ and $T_n + T_{n-4} = 2 T_{n-1}$ -/

private def splitLastBlock : List TriBlock → List TriBlock × TriBlock
  | [] => ([], TriBlock.M)
  | [b] => ([], b)
  | a :: b :: L =>
    let p := splitLastBlock (b :: L)
    (a :: p.1, p.2)

private lemma splitLastBlock_spec :
    ∀ (L : List TriBlock), L ≠ [] →
      (splitLastBlock L).1 ++ [(splitLastBlock L).2] = L
  | [], h => absurd rfl h
  | [b], _ => rfl
  | a :: b :: L, _ => by
    simp only [splitLastBlock, List.cons_append]
    exact congrArg (a :: ·) (splitLastBlock_spec (b :: L) (List.cons_ne_nil _ _))

private lemma splitLastBlock_append_singleton :
    ∀ (L : List TriBlock) (b : TriBlock),
      splitLastBlock (L ++ [b]) = (L, b)
  | [], b => rfl
  | [a], b => rfl
  | a :: c :: L, b => by
    change (a :: (splitLastBlock ((c :: L) ++ [b])).1,
      (splitLastBlock ((c :: L) ++ [b])).2) = (a :: c :: L, b)
    rw [splitLastBlock_append_singleton (c :: L) b]

private lemma length_splitLastBlock {L : List TriBlock} (h : L ≠ []) :
    ((splitLastBlock L).1.map TriBlock.length).sum + (splitLastBlock L).2.length =
      (L.map TriBlock.length).sum := by
  have hs := congrArg (fun M : List TriBlock ↦ (M.map TriBlock.length).sum)
    (splitLastBlock_spec L h)
  simpa [List.map_append, List.sum_append] using hs

private def wordSumToDouble (m : ℕ) :
    TriWordSet (m + 4) ⊕ TriWordSet m → TriWordSet (m + 3) × Bool
  | Sum.inl ⟨L, hL⟩ =>
    have hne : L ≠ [] := by rintro rfl; simp at hL
    have hlen : ((splitLastBlock L).1.map TriBlock.length).sum +
        (splitLastBlock L).2.length = m + 4 := by
      rw [length_splitLastBlock hne, hL]
    if hM : (splitLastBlock L).2 = TriBlock.M then
      ⟨⟨(splitLastBlock L).1, by rw [hM, TriBlock.length_M] at hlen; omega⟩, false⟩
    else if hD : (splitLastBlock L).2 = TriBlock.D then
      ⟨⟨(splitLastBlock L).1 ++ [TriBlock.M], by
        rw [hD, TriBlock.length_D] at hlen
        rw [sum_length_append_singleton, TriBlock.length_M]; omega⟩, true⟩
    else
      ⟨⟨(splitLastBlock L).1 ++ [TriBlock.D], by
        have hT : (splitLastBlock L).2 = TriBlock.T := by
          cases h2 : (splitLastBlock L).2 <;> simp_all
        rw [hT, TriBlock.length_T] at hlen
        rw [sum_length_append_singleton, TriBlock.length_D]; omega⟩, true⟩
  | Sum.inr ⟨L, hL⟩ =>
    ⟨⟨L ++ [TriBlock.T], by
      rw [sum_length_append_singleton, TriBlock.length_T, hL]⟩, true⟩

private def wordDoubleToSum (m : ℕ) :
    TriWordSet (m + 3) × Bool → TriWordSet (m + 4) ⊕ TriWordSet m
  | (⟨L, hL⟩, false) =>
    Sum.inl ⟨L ++ [TriBlock.M], by
      rw [sum_length_append_singleton, TriBlock.length_M, hL]⟩
  | (⟨L, hL⟩, true) =>
    have hne : L ≠ [] := by rintro rfl; simp at hL
    have hlen : ((splitLastBlock L).1.map TriBlock.length).sum +
        (splitLastBlock L).2.length = m + 3 := by
      rw [length_splitLastBlock hne, hL]
    if hM : (splitLastBlock L).2 = TriBlock.M then
      Sum.inl ⟨(splitLastBlock L).1 ++ [TriBlock.D], by
        rw [hM, TriBlock.length_M] at hlen
        rw [sum_length_append_singleton, TriBlock.length_D]; omega⟩
    else if hD : (splitLastBlock L).2 = TriBlock.D then
      Sum.inl ⟨(splitLastBlock L).1 ++ [TriBlock.T], by
        rw [hD, TriBlock.length_D] at hlen
        rw [sum_length_append_singleton, TriBlock.length_T]; omega⟩
    else
      Sum.inr ⟨(splitLastBlock L).1, by
        have hT : (splitLastBlock L).2 = TriBlock.T := by
          cases h2 : (splitLastBlock L).2 <;> simp_all
        rw [hT, TriBlock.length_T] at hlen; omega⟩

private def wordSumEquivDouble (m : ℕ) :
    TriWordSet (m + 4) ⊕ TriWordSet m ≃ TriWordSet (m + 3) × Bool where
  toFun := wordSumToDouble m
  invFun := wordDoubleToSum m
  left_inv x := by
    rcases x with ⟨L, hL⟩ | ⟨L, hL⟩
    · rcases word_last_decomp (by omega) L hL with ⟨L', b, rfl, _⟩
      cases b <;> simp [wordSumToDouble, wordDoubleToSum, splitLastBlock_append_singleton]
    · simp [wordSumToDouble, wordDoubleToSum, splitLastBlock_append_singleton]
  right_inv p := by
    rcases p with ⟨⟨L, hL⟩, flag⟩
    cases flag
    · simp [wordSumToDouble, wordDoubleToSum, splitLastBlock_append_singleton]
    · rcases word_last_decomp (by omega) L hL with ⟨L', b, rfl, _⟩
      cases b <;> simp [wordSumToDouble, wordDoubleToSum, splitLastBlock_append_singleton]

/-- Explicit combinatorial bijection between $\mathcal{G}_{m+4} \dot\cup \mathcal{G}_m$ and
$\mathcal{G}_{m+3} \times \{0, 1\}$ (for $m = n - 6$, between
$\mathcal{G}_{n-2} \dot\cup \mathcal{G}_{n-6}$ and $\mathcal{G}_{n-3} \times \{0, 1\}$). -/
noncomputable def triTilingsSumEquivDouble (m : ℕ) :
    {T : Finpartition (Finset.Icc 1 (m + 4)) // IsTriTiling T} ⊕
      {T : Finpartition (Finset.Icc 1 m) // IsTriTiling T} ≃
    {T : Finpartition (Finset.Icc 1 (m + 3)) // IsTriTiling T} × Bool :=
  ((triTilingsEquivWord (m + 4)).sumCongr (triTilingsEquivWord m)).trans
    ((wordSumEquivDouble m).trans ((triTilingsEquivWord (m + 3)).symm.prodCongr (Equiv.refl Bool)))

/-- Shifted tiling identity $g_{m+4} + g_m = 2 g_{m+3}$. -/
theorem totalTriTilingCount_add_four_add (m : ℕ) :
    totalTriTilingCount (m + 4) + totalTriTilingCount m = 2 * totalTriTilingCount (m + 3) := by
  have hcard := Fintype.card_congr (triTilingsSumEquivDouble m)
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    card_triTilingSet, card_triTilingSet, card_triTilingSet] at hcard
  omega

/-- Tiling identity $g_{n-2} + g_{n-6} = 2 g_{n-3}$ for `6 ≤ n`. -/
theorem totalTriTilingCount_sub_two_add_sub_six {n : ℕ} (hn : 6 ≤ n) :
    totalTriTilingCount (n - 2) + totalTriTilingCount (n - 6) =
      2 * totalTriTilingCount (n - 3) := by
  have h := totalTriTilingCount_add_four_add (n - 6)
  rw [show n - 6 + 4 = n - 2 by omega, show n - 6 + 3 = n - 3 by omega] at h
  exact h

/-- Shifted tribonacci identity $T_{m+4} + T_m = 2 T_{m+3}$. -/
theorem tribonacci_add_four_add (m : ℕ) :
    tribonacci (m + 4) + tribonacci m = 2 * tribonacci (m + 3) := by
  rw [show m + 4 = (m + 1) + 3 by omega, tribonacci_add_three (m + 1), tribonacci_add_three m,
    show m + 1 + 1 = m + 2 by omega]
  omega

/-- Identity $T_n + T_{n-4} = 2 T_{n-1}$ for every `4 ≤ n`. -/
theorem tribonacci_add_sub_four {n : ℕ} (hn : 4 ≤ n) :
    tribonacci n + tribonacci (n - 4) = 2 * tribonacci (n - 1) := by
  have h := tribonacci_add_four_add (n - 4)
  rw [show n - 4 + 4 = n by omega, show n - 4 + 3 = n - 1 by omega] at h
  exact h

/-! ### 3. Breakability and $T_{m+n} = T_m T_n + T_{m+1} T_{n+1} + T_{m-1} T_n + T_m T_{n-1}$ -/

private inductive SplitClass (a b : ℕ) : Type
  | breakable (L₁ : TriWordSet a) (L₂ : TriWordSet b)
  | crossD (ha : 1 ≤ a) (hb : 1 ≤ b) (L₁ : TriWordSet (a - 1)) (L₂ : TriWordSet (b - 1))
  | crossTLeft (ha : 2 ≤ a) (hb : 1 ≤ b) (L₁ : TriWordSet (a - 2)) (L₂ : TriWordSet (b - 1))
  | crossTRight (ha : 1 ≤ a) (hb : 2 ≤ b) (L₁ : TriWordSet (a - 1)) (L₂ : TriWordSet (b - 2))

private def splitClassToWord {a b : ℕ} : SplitClass a b → TriWordSet (a + b)
  | .breakable L₁ L₂ => ⟨L₁.1 ++ L₂.1, by
      simp only [List.map_append, List.sum_append, L₁.2, L₂.2]⟩
  | .crossD ha hb L₁ L₂ => ⟨L₁.1 ++ .D :: L₂.1, by
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
        TriBlock.length_D, L₁.2, L₂.2]
      omega⟩
  | .crossTLeft ha hb L₁ L₂ => ⟨L₁.1 ++ .T :: L₂.1, by
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
        TriBlock.length_T, L₁.2, L₂.2]
      omega⟩
  | .crossTRight ha hb L₁ L₂ => ⟨L₁.1 ++ .T :: L₂.1, by
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
        TriBlock.length_T, L₁.2, L₂.2]
      omega⟩

private def wordToSplitClass : ∀ (L : List TriBlock) (a b : ℕ),
    (L.map TriBlock.length).sum = a + b → SplitClass a b
  | [], a, b, hL => by
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by
      simp only [List.map_nil, List.sum_nil] at hL; omega
    exact .breakable ⟨[], rfl⟩ ⟨[], rfl⟩
  | .M :: L', a, b, hL =>
    if ha : a = 0 then
      .breakable ⟨[], by simp [ha]⟩ ⟨.M :: L', by simpa [ha] using hL⟩
    else
      match wordToSplitClass L' (a - 1) b (by
        simp only [List.map_cons, List.sum_cons, TriBlock.length_M] at hL; omega) with
      | .breakable ⟨L₁, h₁⟩ L₂ =>
        .breakable ⟨.M :: L₁, by simp [h₁]; omega⟩ L₂
      | .crossD ha' hb ⟨L₁, h₁⟩ L₂ =>
        .crossD (by omega) hb ⟨.M :: L₁, by simp [h₁]; omega⟩ L₂
      | .crossTLeft ha' hb ⟨L₁, h₁⟩ L₂ =>
        .crossTLeft (by omega) hb ⟨.M :: L₁, by simp [h₁]; omega⟩ L₂
      | .crossTRight ha' hb ⟨L₁, h₁⟩ L₂ =>
        .crossTRight (by omega) hb ⟨.M :: L₁, by simp [h₁]; omega⟩ L₂
  | .D :: L', a, b, hL =>
    if ha0 : a = 0 then
      .breakable ⟨[], by simp [ha0]⟩ ⟨.D :: L', by simpa [ha0] using hL⟩
    else if ha1 : a = 1 then
      .crossD (by omega) (by
        simp only [List.map_cons, List.sum_cons, TriBlock.length_D] at hL; omega)
        ⟨[], by simp [ha1]⟩ ⟨L', by
          simp only [List.map_cons, List.sum_cons, TriBlock.length_D] at hL; omega⟩
    else
      match wordToSplitClass L' (a - 2) b (by
        simp only [List.map_cons, List.sum_cons, TriBlock.length_D] at hL; omega) with
      | .breakable ⟨L₁, h₁⟩ L₂ =>
        .breakable ⟨.D :: L₁, by simp [h₁]; omega⟩ L₂
      | .crossD ha' hb ⟨L₁, h₁⟩ L₂ =>
        .crossD (by omega) hb ⟨.D :: L₁, by simp [h₁]; omega⟩ L₂
      | .crossTLeft ha' hb ⟨L₁, h₁⟩ L₂ =>
        .crossTLeft (by omega) hb ⟨.D :: L₁, by simp [h₁]; omega⟩ L₂
      | .crossTRight ha' hb ⟨L₁, h₁⟩ L₂ =>
        .crossTRight (by omega) hb ⟨.D :: L₁, by simp [h₁]; omega⟩ L₂
  | .T :: L', a, b, hL =>
    if ha0 : a = 0 then
      .breakable ⟨[], by simp [ha0]⟩ ⟨.T :: L', by simpa [ha0] using hL⟩
    else if ha1 : a = 1 then
      .crossTRight (by omega) (by
        simp only [List.map_cons, List.sum_cons, TriBlock.length_T] at hL; omega)
        ⟨[], by simp [ha1]⟩ ⟨L', by
          simp only [List.map_cons, List.sum_cons, TriBlock.length_T] at hL; omega⟩
    else if ha2 : a = 2 then
      .crossTLeft (by omega) (by
        simp only [List.map_cons, List.sum_cons, TriBlock.length_T] at hL; omega)
        ⟨[], by simp [ha2]⟩ ⟨L', by
          simp only [List.map_cons, List.sum_cons, TriBlock.length_T] at hL; omega⟩
    else
      match wordToSplitClass L' (a - 3) b (by
        simp only [List.map_cons, List.sum_cons, TriBlock.length_T] at hL; omega) with
      | .breakable ⟨L₁, h₁⟩ L₂ =>
        .breakable ⟨.T :: L₁, by simp [h₁]; omega⟩ L₂
      | .crossD ha' hb ⟨L₁, h₁⟩ L₂ =>
        .crossD (by omega) hb ⟨.T :: L₁, by simp [h₁]; omega⟩ L₂
      | .crossTLeft ha' hb ⟨L₁, h₁⟩ L₂ =>
        .crossTLeft (by omega) hb ⟨.T :: L₁, by simp [h₁]; omega⟩ L₂
      | .crossTRight ha' hb ⟨L₁, h₁⟩ L₂ =>
        .crossTRight (by omega) hb ⟨.T :: L₁, by simp [h₁]; omega⟩ L₂

private lemma wordToSplitClass_splitClassToWord :
    ∀ {a b : ℕ} (c : SplitClass a b),
      wordToSplitClass (splitClassToWord c).1 a b (splitClassToWord c).2 = c := by
  intro a b c
  rcases c with ⟨⟨L₁, h₁⟩, ⟨L₂, h₂⟩⟩ | ⟨ha, hb, ⟨L₁, h₁⟩, ⟨L₂, h₂⟩⟩ |
    ⟨ha, hb, ⟨L₁, h₁⟩, ⟨L₂, h₂⟩⟩ | ⟨ha, hb, ⟨L₁, h₁⟩, ⟨L₂, h₂⟩⟩
  · induction L₁ generalizing a with
    | nil =>
      simp only [List.map_nil, List.sum_nil] at h₁
      obtain ⟨rfl⟩ : a = 0 := h₁.symm
      cases L₂ with
      | nil =>
        obtain ⟨rfl⟩ : b = 0 := by simpa using h₂.symm
        simp [splitClassToWord, wordToSplitClass]
      | cons d L₂' => cases d <;> simp [splitClassToWord, wordToSplitClass]
    | cons d L₁' ih =>
      cases d <;> simp only [List.map_cons, List.sum_cons, TriBlock.length_M,
        TriBlock.length_D, TriBlock.length_T] at h₁
      · have ih' := ih (a := a - 1) (by omega)
        dsimp [splitClassToWord, wordToSplitClass] at ih' ⊢
        simp only [dite_eq_right (show a ≠ 0 by omega)]
        rw [ih']
      · have ih' := ih (a := a - 2) (by omega)
        dsimp [splitClassToWord, wordToSplitClass] at ih' ⊢
        simp only [dite_eq_right (show a ≠ 0 by omega), dite_eq_right (show a ≠ 1 by omega)]
        rw [ih']
      · have ih' := ih (a := a - 3) (by omega)
        dsimp [splitClassToWord, wordToSplitClass] at ih' ⊢
        simp only [dite_eq_right (show a ≠ 0 by omega), dite_eq_right (show a ≠ 1 by omega),
          dite_eq_right (show a ≠ 2 by omega)]
        rw [ih']
  · induction L₁ generalizing a with
    | nil =>
      simp only [List.map_nil, List.sum_nil] at h₁
      obtain ⟨rfl⟩ : a = 1 := by omega
      simp [splitClassToWord, wordToSplitClass]
    | cons d L₁' ih =>
      cases d <;> simp only [List.map_cons, List.sum_cons, TriBlock.length_M,
        TriBlock.length_D, TriBlock.length_T] at h₁
      · have ih' := ih (a := a - 1) (by omega) (by omega)
        dsimp [splitClassToWord, wordToSplitClass] at ih' ⊢
        simp only [dite_eq_right (show a ≠ 0 by omega)]
        rw [ih']
      · have ih' := ih (a := a - 2) (by omega) (by omega)
        dsimp [splitClassToWord, wordToSplitClass] at ih' ⊢
        simp only [dite_eq_right (show a ≠ 0 by omega), dite_eq_right (show a ≠ 1 by omega)]
        rw [ih']
      · have ih' := ih (a := a - 3) (by omega) (by omega)
        dsimp [splitClassToWord, wordToSplitClass] at ih' ⊢
        simp only [dite_eq_right (show a ≠ 0 by omega), dite_eq_right (show a ≠ 1 by omega),
          dite_eq_right (show a ≠ 2 by omega)]
        rw [ih']
  · induction L₁ generalizing a with
    | nil =>
      simp only [List.map_nil, List.sum_nil] at h₁
      obtain ⟨rfl⟩ : a = 2 := by omega
      simp [splitClassToWord, wordToSplitClass]
    | cons d L₁' ih =>
      cases d <;> simp only [List.map_cons, List.sum_cons, TriBlock.length_M,
        TriBlock.length_D, TriBlock.length_T] at h₁
      · have ih' := ih (a := a - 1) (by omega) (by omega)
        dsimp [splitClassToWord, wordToSplitClass] at ih' ⊢
        simp only [dite_eq_right (show a ≠ 0 by omega)]
        rw [ih']
      · have ih' := ih (a := a - 2) (by omega) (by omega)
        dsimp [splitClassToWord, wordToSplitClass] at ih' ⊢
        simp only [dite_eq_right (show a ≠ 0 by omega), dite_eq_right (show a ≠ 1 by omega)]
        rw [ih']
      · have ih' := ih (a := a - 3) (by omega) (by omega)
        dsimp [splitClassToWord, wordToSplitClass] at ih' ⊢
        simp only [dite_eq_right (show a ≠ 0 by omega), dite_eq_right (show a ≠ 1 by omega),
          dite_eq_right (show a ≠ 2 by omega)]
        rw [ih']
  · induction L₁ generalizing a with
    | nil =>
      simp only [List.map_nil, List.sum_nil] at h₁
      obtain ⟨rfl⟩ : a = 1 := by omega
      simp [splitClassToWord, wordToSplitClass]
    | cons d L₁' ih =>
      cases d <;> simp only [List.map_cons, List.sum_cons, TriBlock.length_M,
        TriBlock.length_D, TriBlock.length_T] at h₁
      · have ih' := ih (a := a - 1) (by omega) (by omega)
        dsimp [splitClassToWord, wordToSplitClass] at ih' ⊢
        simp only [dite_eq_right (show a ≠ 0 by omega)]
        rw [ih']
      · have ih' := ih (a := a - 2) (by omega) (by omega)
        dsimp [splitClassToWord, wordToSplitClass] at ih' ⊢
        simp only [dite_eq_right (show a ≠ 0 by omega), dite_eq_right (show a ≠ 1 by omega)]
        rw [ih']
      · have ih' := ih (a := a - 3) (by omega) (by omega)
        dsimp [splitClassToWord, wordToSplitClass] at ih' ⊢
        simp only [dite_eq_right (show a ≠ 0 by omega), dite_eq_right (show a ≠ 1 by omega),
          dite_eq_right (show a ≠ 2 by omega)]
        rw [ih']

private lemma splitClassToWord_wordToSplitClass :
    ∀ (L : List TriBlock) (a b : ℕ) (hL : (L.map TriBlock.length).sum = a + b),
      splitClassToWord (wordToSplitClass L a b hL) = ⟨L, hL⟩
  | [], a, b, hL => by
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by
      simp only [List.map_nil, List.sum_nil] at hL; omega
    apply Subtype.ext
    simp [wordToSplitClass, splitClassToWord]
  | .M :: L', a, b, hL => by
    apply Subtype.ext
    dsimp [wordToSplitClass]
    split_ifs with ha
    · simp [splitClassToWord]
    · have ih := congrArg Subtype.val
        (splitClassToWord_wordToSplitClass L' (a - 1) b (by
          simp only [List.map_cons, List.sum_cons, TriBlock.length_M] at hL; omega))
      rcases h : wordToSplitClass L' (a - 1) b (by
        simp only [List.map_cons, List.sum_cons, TriBlock.length_M] at hL; omega) with
        ⟨L₁, L₂⟩ | ⟨ha', hb, L₁, L₂⟩ | ⟨ha', hb, L₁, L₂⟩ | ⟨ha', hb, L₁, L₂⟩ <;>
        · rw [h] at ih; dsimp [splitClassToWord] at ih ⊢; rw [← ih]
  | .D :: L', a, b, hL => by
    apply Subtype.ext
    dsimp [wordToSplitClass]
    split_ifs with ha0 ha1
    · simp [splitClassToWord]
    · simp [splitClassToWord]
    · have ih := congrArg Subtype.val
        (splitClassToWord_wordToSplitClass L' (a - 2) b (by
          simp only [List.map_cons, List.sum_cons, TriBlock.length_D] at hL; omega))
      rcases h : wordToSplitClass L' (a - 2) b (by
        simp only [List.map_cons, List.sum_cons, TriBlock.length_D] at hL; omega) with
        ⟨L₁, L₂⟩ | ⟨ha', hb, L₁, L₂⟩ | ⟨ha', hb, L₁, L₂⟩ | ⟨ha', hb, L₁, L₂⟩ <;>
        · rw [h] at ih; dsimp [splitClassToWord] at ih ⊢; rw [← ih]
  | .T :: L', a, b, hL => by
    apply Subtype.ext
    dsimp [wordToSplitClass]
    split_ifs with ha0 ha1 ha2
    · simp [splitClassToWord]
    · simp [splitClassToWord]
    · simp [splitClassToWord]
    · have ih := congrArg Subtype.val
        (splitClassToWord_wordToSplitClass L' (a - 3) b (by
          simp only [List.map_cons, List.sum_cons, TriBlock.length_T] at hL; omega))
      rcases h : wordToSplitClass L' (a - 3) b (by
        simp only [List.map_cons, List.sum_cons, TriBlock.length_T] at hL; omega) with
        ⟨L₁, L₂⟩ | ⟨ha', hb, L₁, L₂⟩ | ⟨ha', hb, L₁, L₂⟩ | ⟨ha', hb, L₁, L₂⟩ <;>
        · rw [h] at ih; dsimp [splitClassToWord] at ih ⊢; rw [← ih]

private def splitClassEquivSum (a b : ℕ) :
    SplitClass a b ≃
      (TriWordSet a × TriWordSet b) ⊕
      ({_u : Unit // 1 ≤ a ∧ 1 ≤ b} × (TriWordSet (a - 1) × TriWordSet (b - 1))) ⊕
      ({_u : Unit // 2 ≤ a ∧ 1 ≤ b} × (TriWordSet (a - 2) × TriWordSet (b - 1))) ⊕
      ({_u : Unit // 1 ≤ a ∧ 2 ≤ b} × (TriWordSet (a - 1) × TriWordSet (b - 2))) where
  toFun
    | .breakable L₁ L₂ => Sum.inl (L₁, L₂)
    | .crossD ha hb L₁ L₂ => Sum.inr (Sum.inl (⟨(), ⟨ha, hb⟩⟩, (L₁, L₂)))
    | .crossTLeft ha hb L₁ L₂ => Sum.inr (Sum.inr (Sum.inl (⟨(), ⟨ha, hb⟩⟩, (L₁, L₂))))
    | .crossTRight ha hb L₁ L₂ => Sum.inr (Sum.inr (Sum.inr (⟨(), ⟨ha, hb⟩⟩, (L₁, L₂))))
  invFun
    | Sum.inl (L₁, L₂) => .breakable L₁ L₂
    | Sum.inr (Sum.inl (⟨(), ⟨ha, hb⟩⟩, (L₁, L₂))) => .crossD ha hb L₁ L₂
    | Sum.inr (Sum.inr (Sum.inl (⟨(), ⟨ha, hb⟩⟩, (L₁, L₂)))) => .crossTLeft ha hb L₁ L₂
    | Sum.inr (Sum.inr (Sum.inr (⟨(), ⟨ha, hb⟩⟩, (L₁, L₂)))) => .crossTRight ha hb L₁ L₂
  left_inv c := by cases c <;> rfl
  right_inv x := by rcases x with _ | ⟨⟨⟨⟩, _⟩, _⟩ | ⟨⟨⟨⟩, _⟩, _⟩ | ⟨⟨⟨⟩, _⟩, _⟩ <;> rfl

private lemma card_unit_subtype (P : Prop) [Decidable P] :
    Fintype.card {_u : Unit // P} = if P then 1 else 0 := by
  rw [Fintype.card_subtype, Finset.card_filter, Finset.sum_const, Finset.card_univ,
    Fintype.card_unit, smul_eq_mul, one_mul]

/-- Breakability decomposition for the total number $g_{a+b}$ of tribonacci tilings of $H_{a+b}$
at position `a`: tilings breakable at `a` contribute $g_a g_b$, while unbreakable tilings at `a`
have a slanted dimer $\{a, a+1\}$ or a trimer $\{a-1, a, a+1\}$ or $\{a, a+1, a+2\}$ crossing
position `a`. -/
theorem totalTriTilingCount_add (a b : ℕ) :
    totalTriTilingCount (a + b) =
      totalTriTilingCount a * totalTriTilingCount b +
        (if 1 ≤ a ∧ 1 ≤ b then totalTriTilingCount (a - 1) * totalTriTilingCount (b - 1) else 0) +
        (if 2 ≤ a ∧ 1 ≤ b then totalTriTilingCount (a - 2) * totalTriTilingCount (b - 1) else 0) +
        (if 1 ≤ a ∧ 2 ≤ b then
          totalTriTilingCount (a - 1) * totalTriTilingCount (b - 2) else 0) := by
  classical
  let _ := fintypeTriWordSet
  have heq : TriWordSet (a + b) ≃ SplitClass a b :=
    { toFun := fun w ↦ wordToSplitClass w.1 a b w.2
      invFun := splitClassToWord
      left_inv := fun w ↦ splitClassToWord_wordToSplitClass w.1 a b w.2
      right_inv := wordToSplitClass_splitClassToWord }
  have hcard := Fintype.card_congr (heq.trans (splitClassEquivSum a b))
  simp only [Fintype.card_sum, Fintype.card_prod, card_unit_subtype,
    card_triWordSet] at hcard
  split_ifs at hcard ⊢ <;> omega

/-- Convolution identity for tribonacci numbers:
$T_{m+n} = T_m T_n + T_{m+1} T_{n+1} + T_{m-1} T_n + T_m T_{n-1}$ for all `1 ≤ m` and `1 ≤ n`. -/
theorem tribonacci_add_of_one_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    tribonacci (m + n) =
      tribonacci m * tribonacci n +
        tribonacci (m + 1) * tribonacci (n + 1) +
        tribonacci (m - 1) * tribonacci n +
        tribonacci m * tribonacci (n - 1) := by
  have h := totalTriTilingCount_add (m - 1) (n - 1)
  simp only [totalTriTilingCount_eq_tribonacci] at h
  rw [show m - 1 + (n - 1) + 2 = m + n by omega,
    show m - 1 + 2 = m + 1 by omega, show n - 1 + 2 = n + 1 by omega] at h
  have h11 : (if 1 ≤ m - 1 ∧ 1 ≤ n - 1 then
      tribonacci (m - 1 - 1 + 2) * tribonacci (n - 1 - 1 + 2) else 0) =
      tribonacci m * tribonacci n := by
    split_ifs with hcond
    · rw [show m - 1 - 1 + 2 = m by omega, show n - 1 - 1 + 2 = n by omega]
    · rcases (by omega : m = 1 ∨ n = 1) with rfl | rfl <;> simp
  have h21 : (if 2 ≤ m - 1 ∧ 1 ≤ n - 1 then
      tribonacci (m - 1 - 2 + 2) * tribonacci (n - 1 - 1 + 2) else 0) =
      tribonacci (m - 1) * tribonacci n := by
    split_ifs with hcond
    · rw [show m - 1 - 2 + 2 = m - 1 by omega, show n - 1 - 1 + 2 = n by omega]
    · rcases (by omega : m = 1 ∨ m = 2 ∨ n = 1) with rfl | rfl | rfl <;> simp
  have h12 : (if 1 ≤ m - 1 ∧ 2 ≤ n - 1 then
      tribonacci (m - 1 - 1 + 2) * tribonacci (n - 1 - 2 + 2) else 0) =
      tribonacci m * tribonacci (n - 1) := by
    split_ifs with hcond
    · rw [show m - 1 - 1 + 2 = m by omega, show n - 1 - 2 + 2 = n - 1 by omega]
    · rcases (by omega : m = 1 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> simp
  rw [h11, h21, h12] at h
  omega

/-! ### 4. Leftmost-Tile Convolution Identities (Fibonacci, Narayana, and Padovan) -/

private lemma exists_unique_first_block (X : TriBlock) :
    ∀ (L : List TriBlock), X ∈ L →
      ∃! p : List TriBlock × List TriBlock, L = p.1 ++ X :: p.2 ∧ X ∉ p.1
  | [], h => by simp at h
  | b :: L, h => by
    by_cases hb : b = X
    · subst hb
      refine ⟨([], L), ⟨rfl, by simp⟩, fun ⟨L₁, L₂⟩ ⟨heq, hnot⟩ ↦ ?_⟩
      cases L₁ with
      | nil => simp only [List.nil_append, List.cons.injEq, true_and] at heq; subst heq; rfl
      | cons b₁ L₁' =>
        simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, _⟩
        exact absurd (List.mem_cons_self ..) hnot
    · have hL : X ∈ L := (List.mem_cons.mp h).resolve_left (Ne.symm hb)
      rcases exists_unique_first_block X L hL with ⟨⟨L₁, L₂⟩, ⟨hsplit, hnot⟩, huniq⟩
      refine ⟨(b :: L₁, L₂), ⟨by simp [hsplit], by simp [Ne.symm hb, hnot]⟩, ?_⟩
      rintro ⟨M₁, M₂⟩ ⟨heq, hnot'⟩
      cases M₁ with
      | nil => simp only [List.nil_append, List.cons.injEq] at heq; exact absurd heq.1 hb
      | cons c M₁' =>
        simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, htail⟩
        exact congrArg (fun q : List TriBlock × List TriBlock ↦ (b :: q.1, q.2))
          (huniq (M₁', M₂) ⟨htail, fun hmem ↦ hnot' (List.mem_cons_of_mem _ hmem)⟩)

private noncomputable def triTilingNoBlockCount (X : TriBlock) (n : ℕ) : ℕ :=
  #((Finset.univ : Finset (TriTilingSet n)).filter fun T ↦ X ∉ (triTilingsEquivWord n T).1)

private abbrev TriWordNoBlockSet (X : TriBlock) (n : ℕ) :=
  {L : List TriBlock // (L.map TriBlock.length).sum = n ∧ X ∉ L}

@[instance_reducible]
private noncomputable def fintypeTriWordNoBlockSet (X : TriBlock) (n : ℕ) :
    Fintype (TriWordNoBlockSet X n) :=
  let _ := fintypeTriWordSet n
  Fintype.ofEquiv {w : TriWordSet n // X ∉ w.1}
    { toFun := fun w ↦ ⟨w.1.1, w.1.2, w.2⟩
      invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, w.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma card_triWordNoBlockSet (X : TriBlock) (n : ℕ) :
    @Fintype.card (TriWordNoBlockSet X n) (fintypeTriWordNoBlockSet X n) =
      triTilingNoBlockCount X n := by
  let _ := fintypeTriWordSet n
  let _ := fintypeTriWordNoBlockSet X n
  unfold triTilingNoBlockCount
  have heq : TriWordNoBlockSet X n ≃ {T : TriTilingSet n // X ∉ (triTilingsEquivWord n T).1} :=
    { toFun := fun w ↦ ⟨(triTilingsEquivWord n).symm ⟨w.1, w.2.1⟩, by
        simpa [(triTilingsEquivWord n).apply_symm_apply] using w.2.2⟩
      invFun := fun T ↦ ⟨(triTilingsEquivWord n T).1, (triTilingsEquivWord n T).2, T.2⟩
      left_inv := fun w ↦ by
        apply Subtype.ext; dsimp
        exact congrArg Subtype.val ((triTilingsEquivWord n).apply_symm_apply ⟨w.1, w.2.1⟩)
      right_inv := fun T ↦ by
        apply Subtype.ext; dsimp
        exact (triTilingsEquivWord n).symm_apply_apply T.1 }
  rw [Fintype.card_congr heq, Fintype.card_subtype]

private lemma totalTriTilingCount_sub_noBlock_eq_sum (X : TriBlock) (n : ℕ) :
    totalTriTilingCount n - triTilingNoBlockCount X n =
      ∑ k ∈ Finset.Icc 1 (n + 1 - X.length),
        triTilingNoBlockCount X (k - 1) * totalTriTilingCount (n + 1 - k - X.length) := by
  let _ := fintypeTriWordSet
  let _ := fintypeTriWordNoBlockSet X
  have hpart := Finset.card_filter_add_card_filter_not (fun w : TriWordSet n ↦ X ∈ w.1)
    (s := Finset.univ)
  rw [Finset.card_univ, card_triWordSet] at hpart
  have hno : #((Finset.univ : Finset (TriWordSet n)).filter fun w ↦ ¬ X ∈ w.1) =
      triTilingNoBlockCount X n := by
    rw [← Fintype.card_subtype, ← card_triWordNoBlockSet X n]
    exact Fintype.card_congr
      { toFun := fun w ↦ ⟨w.1.1, w.1.2, w.2⟩
        invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, w.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hno] at hpart
  have hyes : #((Finset.univ : Finset (TriWordSet n)).filter fun w ↦ X ∈ w.1) =
      totalTriTilingCount n - triTilingNoBlockCount X n := by omega
  rw [← hyes]
  have heq : {w : TriWordSet n // X ∈ w.1} ≃
      Σ k : Finset.Icc 1 (n + 1 - X.length),
        TriWordNoBlockSet X (k.1 - 1) × TriWordSet (n + 1 - k.1 - X.length) :=
    { toFun := fun ⟨⟨L, hL⟩, hmem⟩ ↦
        let hex := (exists_unique_first_block X L hmem).exists
        let p := Classical.choose hex
        have hp : L = p.1 ++ X :: p.2 ∧ X ∉ p.1 := Classical.choose_spec hex
        have hlen : (p.1.map TriBlock.length).sum +
            (X.length + (p.2.map TriBlock.length).sum) = n := by
          have h := hL
          rw [hp.1, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h
          exact h
        let k := (p.1.map TriBlock.length).sum + 1
        have hk : k ∈ Finset.Icc 1 (n + 1 - X.length) :=
          Finset.mem_Icc.mpr ⟨by dsimp only [k]; omega, by dsimp only [k]; omega⟩
        ⟨⟨k, hk⟩, ⟨⟨p.1, by dsimp only [k]; omega, hp.2⟩, ⟨p.2, by dsimp only [k]; omega⟩⟩⟩
      invFun := fun ⟨k_sub, ⟨⟨L₁, h₁, _⟩, ⟨L₂, h₂⟩⟩⟩ ↦ by
        have hk := k_sub.2
        rw [Finset.mem_Icc] at hk
        refine ⟨⟨L₁ ++ X :: L₂, ?_⟩, by simp⟩
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, h₁, h₂]
        omega
      left_inv := fun ⟨⟨L, hL⟩, hmem⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; dsimp
        exact (Classical.choose_spec (exists_unique_first_block X L hmem).exists).1.symm
      right_inv := fun ⟨k_sub, ⟨⟨L₁, h₁, hnot⟩, ⟨L₂, h₂⟩⟩⟩ ↦ by
        rcases k_sub with ⟨k', hk'⟩
        rw [Finset.mem_Icc] at hk'
        have hex := (exists_unique_first_block X (L₁ ++ X :: L₂) (by simp)).exists
        have hu := (exists_unique_first_block X (L₁ ++ X :: L₂) (by simp)).unique
          (Classical.choose_spec hex) (y₂ := (L₁, L₂)) ⟨rfl, hnot⟩
        have hfst : (Classical.choose hex).1 = L₁ := congrArg Prod.fst hu
        have hsnd : (Classical.choose hex).2 = L₂ := congrArg Prod.snd hu
        have hk_eq : ((Classical.choose hex).1.map TriBlock.length).sum + 1 = k' := by
          rw [hfst, h₁]; dsimp only; omega
        subst hk_eq
        dsimp only
        congr 1
        exact Prod.ext (Subtype.ext hfst) (Subtype.ext hsnd) }
  rw [← Fintype.card_subtype, Fintype.card_congr heq, Fintype.card_sigma]
  simp only [Fintype.card_prod, card_triWordNoBlockSet, card_triWordSet]
  rw [Finset.sum_coe_sort (Finset.Icc 1 (n + 1 - X.length))
    (fun k ↦ triTilingNoBlockCount X (k - 1) * totalTriTilingCount (n + 1 - k - X.length))]

private lemma triTilingNoBlockCount_eq_card_zero_weight (X : TriBlock) (n : ℕ) (w : TriBlock → ℕ)
    (hwX : 0 < w X) (hwOther : ∀ b, b ≠ X → w b = 0)
    (countFn : Finpartition (Finset.Icc 1 n) → ℕ)
    (hcount : ∀ T : TriTilingSet n, countFn T.1 = ((triTilingsEquivWord n T).1.map w).sum) :
    triTilingNoBlockCount X n =
      #(((Finset.univ : Finset (Finpartition (Finset.Icc 1 n))).filter IsTriTiling).filter
        fun T ↦ countFn T = 0) := by
  rw [Finset.filter_filter]
  unfold triTilingNoBlockCount
  refine Finset.card_bij
    (fun T _ ↦ T.1)
    (fun T hT ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun T hT ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    refine ⟨T.2, ?_⟩
    rw [hcount T, List.sum_eq_zero_iff]
    intro x hx
    rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    exact hwOther b fun hEq ↦ hT (hEq ▸ hb)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    refine ⟨⟨T, hT.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have hc := hT.2
    rw [hcount ⟨T, hT.1⟩] at hc
    intro hmem
    have hle : w X ≤ ((triTilingsEquivWord n ⟨T, hT.1⟩).1.map w).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hmem)
    omega

private lemma triTilingNoBlockCount_T (n : ℕ) :
    triTilingNoBlockCount .T n = Nat.fib (n + 1) := by
  rw [← triTilingTrimerCount_zero_right, triTilingTrimerCount_def, triTilings_def]
  exact triTilingNoBlockCount_eq_card_zero_weight .T n TriBlock.trimers (by decide)
    (fun b hb ↦ by cases b <;> simp_all) _ trimerCount_eq_sum_trimers_word

private lemma triTilingNoBlockCount_D (n : ℕ) :
    triTilingNoBlockCount .D n = narayanaCow n := by
  rw [← triTilingDimerCount_zero_right, triTilingDimerCount_def, triTilings_def]
  exact triTilingNoBlockCount_eq_card_zero_weight .D n TriBlock.dimers (by decide)
    (fun b hb ↦ by cases b <;> simp_all) _ slantedDimerCount_eq_sum_dimers_word

private lemma triTilingNoBlockCount_M (n : ℕ) :
    triTilingNoBlockCount .M n = padovan (n + 3) := by
  rw [← triTilingMonomerCount_zero_right, triTilingMonomerCount_def, triTilings_def]
  exact triTilingNoBlockCount_eq_card_zero_weight .M n TriBlock.monomers (by decide)
    (fun b hb ↦ by cases b <;> simp_all) _ triMonomerCount_eq_sum_monomers_word

/-- Leftmost-trimer decomposition for tribonacci tilings of $H_n$:
$T_{n+2} - F_{n+1} = \sum_{k=1}^{n-2} F_k T_{n-k}$. -/
theorem tribonacci_add_two_sub_fib (n : ℕ) :
    tribonacci (n + 2) - Nat.fib (n + 1) =
      ∑ k ∈ Finset.Icc 1 (n - 2), Nat.fib k * tribonacci (n - k) := by
  have h := totalTriTilingCount_sub_noBlock_eq_sum .T n
  rw [totalTriTilingCount_eq_tribonacci, triTilingNoBlockCount_T, TriBlock.length_T] at h
  rw [h, show n + 1 - 3 = n - 2 by omega]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [triTilingNoBlockCount_T, totalTriTilingCount_eq_tribonacci,
    show k - 1 + 1 = k by omega, show n + 1 - k - 3 + 2 = n - k by omega]

/-- Frontczak's tribonacci-Fibonacci convolution identity on `ℕ`:
$T_{n+2} = F_{n+1} + \sum_{k=0}^{n} F_k T_{n-k}$. -/
theorem tribonacci_add_two_eq_fib_add_sum (n : ℕ) :
    tribonacci (n + 2) =
      Nat.fib (n + 1) + ∑ k ∈ Finset.range (n + 1), Nat.fib k * tribonacci (n - k) := by
  have hsub := tribonacci_add_two_sub_fib n
  have hle_fib : Nat.fib (n + 1) ≤ tribonacci (n + 2) := by
    rw [← totalTriTilingCount_eq_tribonacci, ← triTilingNoBlockCount_T, triTilingNoBlockCount,
      totalTriTilingCount_def, triTilings_def]
    exact Finset.card_le_card_of_injOn (f := fun T : TriTilingSet n ↦ T.1)
      (fun T _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
  have hsum : ∑ k ∈ Finset.range (n + 1), Nat.fib k * tribonacci (n - k) =
      ∑ k ∈ Finset.Icc 1 (n - 2), Nat.fib k * tribonacci (n - k) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.fib_zero, zero_mul, add_zero]
    have hrange : (Finset.range n).image (· + 1) = Finset.Icc 1 n := by
      ext x; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      exact ⟨fun ⟨j, hj, hjx⟩ ↦ ⟨by omega, by omega⟩, fun ⟨hx1, hxn⟩ ↦ ⟨x - 1, by omega, by omega⟩⟩
    have hicc : ∑ k ∈ Finset.Icc 1 n, Nat.fib k * tribonacci (n - k) =
        ∑ k ∈ Finset.range n, Nat.fib (k + 1) * tribonacci (n - (k + 1)) := by
      rw [← hrange, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
    rw [← hicc]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun k hk hnot ↦ ?_
    rw [Finset.mem_Icc] at hk hnot
    have hk_gt : n - 2 < k := by omega
    rcases (by omega : n - k = 0 ∨ n - k = 1) with h0 | h1
    · rw [h0, tribonacci_zero, mul_zero]
    · rw [h1, tribonacci_one, mul_zero]
  rw [hsum]
  omega

/-- Frontczak's tribonacci-Fibonacci convolution identity using the bilateral extension
`intTribonacci` (with $T_{-1} = 1$):
$T_{n+2} = \sum_{k=0}^{n+1} F_k T_{n-k}$ for every `n : ℕ`. -/
theorem tribonacci_add_two_eq_sum_intTribonacci (n : ℕ) :
    (tribonacci (n + 2) : ℤ) =
      ∑ k ∈ Finset.range (n + 2), (Nat.fib k : ℤ) * intTribonacci ((n : ℤ) - k) := by
  rw [Finset.sum_range_succ,
    show (n : ℤ) - ((n + 1 : ℕ) : ℤ) = (-1 : ℤ) by omega,
    intTribonacci_neg_one, mul_one]
  conv_rhs => rw [add_comm]
  have hcast : ((tribonacci (n + 2) : ℕ) : ℤ) =
      (Nat.fib (n + 1) : ℤ) +
        ∑ k ∈ Finset.range (n + 1), (Nat.fib k : ℤ) * (tribonacci (n - k) : ℤ) := by
    exact_mod_cast tribonacci_add_two_eq_fib_add_sum n
  rw [hcast]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [show (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) by omega, intTribonacci_ofNat]

/-- Leftmost-dimer decomposition for tribonacci tilings of $H_n$:
$T_{n+2} - N_n = \sum_{k=1}^{n-1} N_{k-1} T_{n-k+1}$. -/
theorem tribonacci_add_two_sub_narayanaCow (n : ℕ) :
    tribonacci (n + 2) - narayanaCow n =
      ∑ k ∈ Finset.Icc 1 (n - 1), narayanaCow (k - 1) * tribonacci (n - k + 1) := by
  have h := totalTriTilingCount_sub_noBlock_eq_sum .D n
  rw [totalTriTilingCount_eq_tribonacci, triTilingNoBlockCount_D, TriBlock.length_D] at h
  rw [h, show n + 1 - 2 = n - 1 by omega]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [triTilingNoBlockCount_D, totalTriTilingCount_eq_tribonacci,
    show n + 1 - k - 2 + 2 = n - k + 1 by omega]

/-- Tribonacci-Narayana convolution identity:
$T_{n+2} = \sum_{k=0}^{n} N_k T_{n-k} + N_n$ for every `n : ℕ`. -/
theorem tribonacci_add_two_eq_sum_narayanaCow (n : ℕ) :
    tribonacci (n + 2) =
      (∑ k ∈ Finset.range (n + 1), narayanaCow k * tribonacci (n - k)) + narayanaCow n := by
  have hsub := tribonacci_add_two_sub_narayanaCow n
  have hle_nar : narayanaCow n ≤ tribonacci (n + 2) := by
    rw [← totalTriTilingCount_eq_tribonacci, ← triTilingNoBlockCount_D, triTilingNoBlockCount,
      totalTriTilingCount_def, triTilings_def]
    exact Finset.card_le_card_of_injOn (f := fun T : TriTilingSet n ↦ T.1)
      (fun T _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
  have hsum : ∑ k ∈ Finset.range (n + 1), narayanaCow k * tribonacci (n - k) =
      ∑ k ∈ Finset.Icc 1 (n - 1), narayanaCow (k - 1) * tribonacci (n - k + 1) := by
    have hbij : ∑ k ∈ Finset.Icc 1 (n - 1), narayanaCow (k - 1) * tribonacci (n - k + 1) =
        ∑ j ∈ Finset.range (n - 1), narayanaCow j * tribonacci (n - j) := by
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun j hj ↦ by
          rw [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          rw [show n - k + 1 = n - (k - 1) by omega])
    rw [hbij]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot ↦ ?_
    rw [Finset.mem_range] at hj hnot
    rcases (by omega : n - j = 0 ∨ n - j = 1) with h0 | h1
    · rw [h0, tribonacci_zero, mul_zero]
    · rw [h1, tribonacci_one, mul_zero]
  rw [hsum]
  omega

/-- Leftmost-monomer decomposition for tribonacci tilings of $H_n$:
$T_{n+2} - P_{n+3} = \sum_{k=1}^{n} P_{k+2} T_{n-k+2}$. -/
theorem tribonacci_add_two_sub_padovan (n : ℕ) :
    tribonacci (n + 2) - padovan (n + 3) =
      ∑ k ∈ Finset.Icc 1 n, padovan (k + 2) * tribonacci (n - k + 2) := by
  have h := totalTriTilingCount_sub_noBlock_eq_sum .M n
  rw [totalTriTilingCount_eq_tribonacci, triTilingNoBlockCount_M, TriBlock.length_M] at h
  rw [h, show n + 1 - 1 = n by omega]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [triTilingNoBlockCount_M, totalTriTilingCount_eq_tribonacci,
    show k - 1 + 3 = k + 2 by omega, show n + 1 - k - 1 + 2 = n - k + 2 by omega]

/-- Tribonacci-Padovan convolution identity:
$T_{n+2} = \sum_{k=1}^{n} P_{k+2} T_{n-k+2} + P_{n+3}$ for every `n : ℕ`. -/
theorem tribonacci_add_two_eq_sum_padovan (n : ℕ) :
    tribonacci (n + 2) =
      (∑ k ∈ Finset.Icc 1 n, padovan (k + 2) * tribonacci (n - k + 2)) + padovan (n + 3) := by
  have hsub := tribonacci_add_two_sub_padovan n
  have hle_pad : padovan (n + 3) ≤ tribonacci (n + 2) := by
    rw [← totalTriTilingCount_eq_tribonacci, ← triTilingNoBlockCount_M, triTilingNoBlockCount,
      totalTriTilingCount_def, triTilings_def]
    exact Finset.card_le_card_of_injOn (f := fun T : TriTilingSet n ↦ T.1)
      (fun T _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
  omega

end Papers.arxiv_2203_11761
