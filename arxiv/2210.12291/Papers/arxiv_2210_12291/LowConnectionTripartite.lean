module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Araujo, Kareem Benaissa, Richard Bi,
   Sean English, Shengan Wu, Pai Zheng, "Rainbow Connection for Complete Multipartite Graphs",
   arXiv:2210.12291, https://arxiv.org/abs/2210.12291, DOI:
   https://doi.org/10.2140/involve.2025.18.755. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.RainbowConnectivity
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-!
# Tripartite Complete Multipartite Graphs with Rainbow $2$-Connection Number $2$

This module formalizes Theorems 4.2 and 4.3 of Araujo, Benaissa, Bi, English, Wu, and Zheng
(`arXiv:2210.12291`), establishing two families of complete tripartite graphs with rainbow
$2$-connection number $\mathrm{rc}_2(G) = 2$ under standard Lean axioms:

1. **Asymmetric $3$-partite bound**: for all integers $n \ge 2$ and
   $1 \le m \le 4^{\lfloor n / 2 \rfloor}$, $\mathrm{rc}_2(K_{m, n, n}) = 2$ (formalized as
   `rainbowKConnectionNumber_completeMultipartiteGraph_three_eq_two` in
   `Papers.arxiv_2210_12291`).
2. **Exact evaluation for $K_{2, 4, 16}$**: $\mathrm{rc}_2(K_{2, 4, 16}) = 2$ (formalized as
   `rainbowKConnectionNumber_completeMultipartiteGraph_two_four_sixteen` in
   `Papers.arxiv_2210_12291`).

## Main declarations

- `Papers.arxiv_2210_12291.rainbowKConnectionNumber_completeMultipartiteGraph_three_eq_two`
- `Papers.arxiv_2210_12291.rainbowKConnectionNumber_completeMultipartiteGraph_two_four_sixteen`

## Source correspondence

Corresponds to `main.tex`, lines 540–660 (`arXiv:2210.12291`):
- Theorem 4.2:
  `Papers.arxiv_2210_12291.rainbowKConnectionNumber_completeMultipartiteGraph_three_eq_two`.
- Theorem 4.3 (, Figure 4 ):
  `Papers.arxiv_2210_12291.rainbowKConnectionNumber_completeMultipartiteGraph_two_four_sixteen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_12291

open SimpleGraph

section Helpers

private lemma cmpAdj {V : Fin 3 → Type*} {i₁ i₂ : Fin 3} (h : i₁ ≠ i₂) {x₁ : V i₁} {x₂ : V i₂} :
    (completeMultipartiteGraph V).Adj ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ := h

private lemma twoStepPairWitness {V : Type*} {G : SimpleGraph V} {c₀ : Sym2 V → Fin 2}
    {u v w₀ w₁ : V} (huv : u ≠ v) (hw : w₀ ≠ w₁)
    (h0a : G.Adj u w₀) (h0b : G.Adj w₀ v) (h1a : G.Adj u w₁) (h1b : G.Adj w₁ v)
    (hrb0 : c₀ s(u, w₀) ≠ c₀ s(w₀, v)) (hrb1 : c₀ s(u, w₁) ≠ c₀ s(w₁, v)) :
    ∃ P : Fin 2 → G.Walk u v, Function.Injective P ∧ (∀ t, (P t).IsPath) ∧
      (∀ t, (P t).IsRainbow (EdgeLabeling.ofSym2 G c₀)) ∧
      Pairwise fun s t ↦ (P s).InternallyDisjoint (P t) := by
  let P : Fin 2 → G.Walk u v := fun t ↦
    if t = 0 then Walk.twoStep h0a h0b else Walk.twoStep h1a h1b
  let S : Fin 2 → Set V := fun t ↦ if t = 0 then {w₀} else {w₁}
  obtain ⟨hinj, hdisj⟩ := Walk.injective_and_pairwise_internallyDisjoint_of_sets (P := P) (S := S)
    (fun t ↦ by fin_cases t <;> simp [P, S])
    (fun t x hx ↦ by
      fin_cases t
      · simp only [S, Fin.zero_eta, ↓reduceIte, Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨h0a.ne.symm, h0b.ne⟩
      · simp only [S, Fin.mk_one, one_ne_zero, ↓reduceIte, Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨h1a.ne.symm, h1b.ne⟩)
    (fun t x hx ↦ by
      fin_cases t
      · simp only [P, S, Fin.zero_eta, ↓reduceIte, Walk.support_twoStep, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_singleton_iff] at hx ⊢
        tauto
      · simp only [P, S, Fin.mk_one, one_ne_zero, ↓reduceIte, Walk.support_twoStep,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_singleton_iff] at hx ⊢
        tauto)
    (fun s t hst ↦ by
      fin_cases s <;> fin_cases t
      · exact (hst rfl).elim
      · simp [Function.onFun, S, hw]
      · simp [Function.onFun, S, hw.symm]
      · exact (hst rfl).elim)
  refine ⟨P, hinj, fun t ↦ ?_, fun t ↦ ?_, hdisj⟩
  · fin_cases t <;> simp [P, huv]
  · fin_cases t <;> simp [P, Walk.isRainbow_twoStep, hrb0, hrb1]

private lemma edgeAndTwoStepWitness {V : Type*} {G : SimpleGraph V} {c₀ : Sym2 V → Fin 2}
    {u v w : V} (hadj : G.Adj u v) (h1 : G.Adj u w) (h2 : G.Adj w v)
    (hrb : c₀ s(u, w) ≠ c₀ s(w, v)) :
    ∃ P : Fin 2 → G.Walk u v, Function.Injective P ∧ (∀ t, (P t).IsPath) ∧
      (∀ t, (P t).IsRainbow (EdgeLabeling.ofSym2 G c₀)) ∧
      Pairwise fun s t ↦ (P s).InternallyDisjoint (P t) := by
  let q : G.Walk u v := Walk.twoStep h1 h2
  obtain ⟨hinj, hdisj⟩ := Walk.injective_and_pairwise_internallyDisjoint_cons_toWalk hadj
    (P := fun _ : Fin 1 ↦ q) (S := fun _ : Fin 1 ↦ ({w} : Set V))
    (fun _ ↦ ⟨w, by simp [q], rfl⟩)
    (fun _ x hx ↦ by
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact ⟨h1.ne.symm, h2.ne⟩)
    (fun _ x hx ↦ by
      simp only [q, Walk.support_twoStep, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl))
    (fun a b hab ↦ (hab (Subsingleton.elim a b)).elim)
  refine ⟨Fin.cons hadj.toWalk (fun _ ↦ q), hinj, fun t ↦ ?_, fun t ↦ ?_, hdisj⟩
  · induction t using Fin.cases with
    | zero => exact hadj.isPath_toWalk
    | succ _ => simp [q, hadj.ne]
  · induction t using Fin.cases with
    | zero => exact Walk.isRainbow_toWalk hadj _
    | succ _ =>
      rw [Fin.cons_succ, Walk.isRainbow_twoStep]
      exact hrb

end Helpers

section Theorem42

private abbrev BitPairWord (s : ℕ) := Fin s → Fin 2 × Fin 2

private def defaultBitPairWord (s : ℕ) : BitPairWord s := fun _ ↦ (1, 0)

private lemma exists_bitPairCode {m s : ℕ} (hm_lo : 1 ≤ m) (hm_hi : m ≤ 4 ^ s) :
    ∃ code : Fin m ↪ BitPairWord s, code ⟨0, hm_lo⟩ = defaultBitPairWord s := by
  classical
  have hcard : Fintype.card (BitPairWord s) = 4 ^ s := by
    simp [BitPairWord, Fintype.card_prod]
  let e := Fintype.equivFin (BitPairWord s)
  let z : Fin (Fintype.card (BitPairWord s)) := ⟨0, by omega⟩
  let eqv : BitPairWord s ≃ Fin (Fintype.card (BitPairWord s)) :=
    e.trans (Equiv.swap (e (defaultBitPairWord s)) z)
  let emb : Fin m ↪ Fin (Fintype.card (BitPairWord s)) :=
    Fin.castLEEmb (by omega)
  refine ⟨emb.trans eqv.symm.toEmbedding, ?_⟩
  apply eqv.injective
  simp [emb, eqv, z]

private def bucketIndex {n : ℕ} (hn : 2 ≤ n) (j : Fin n) : Fin (n / 2) :=
  ⟨min (j.val / 2) (n / 2 - 1), by omega⟩

private def evenPairVertex {n : ℕ} (t : Fin (n / 2)) : Fin n :=
  ⟨2 * t.val, by omega⟩

private def oddPairVertex {n : ℕ} (t : Fin (n / 2)) : Fin n :=
  ⟨2 * t.val + 1, by omega⟩

private lemma evenPairVertex_ne_oddPairVertex {n : ℕ} (t : Fin (n / 2)) :
    evenPairVertex t ≠ oddPairVertex t := by
  intro h
  have hv := congrArg Fin.val h
  simp [evenPairVertex, oddPairVertex] at hv

private lemma bucketIndex_evenPairVertex {n : ℕ} (hn : 2 ≤ n) (t : Fin (n / 2)) :
    bucketIndex hn (evenPairVertex t) = t := by
  ext
  simp [bucketIndex, evenPairVertex]
  omega

private lemma bucketIndex_oddPairVertex {n : ℕ} (hn : 2 ≤ n) (t : Fin (n / 2)) :
    bucketIndex hn (oddPairVertex t) = t := by
  ext
  simp [bucketIndex, oddPairVertex]
  omega

private lemma exists_ne_bucketIndex_eq {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    ∃ j' : Fin n, j' ≠ j ∧ bucketIndex hn j' = bucketIndex hn j := by
  let t := bucketIndex hn j
  by_cases hj : j = evenPairVertex t
  · refine ⟨oddPairVertex t, ?_, bucketIndex_oddPairVertex hn t⟩
    rw [hj]
    exact (evenPairVertex_ne_oddPairVertex t).symm
  · exact ⟨evenPairVertex t, Ne.symm hj, bucketIndex_evenPairVertex hn t⟩

private abbrev Thm42Vert (m n : ℕ) := Σ i : Fin 3, ![Fin m, Fin n, Fin n] i

private abbrev mkPart0 {m n : ℕ} (i : Fin m) : Thm42Vert m n := ⟨0, i⟩
private abbrev mkPart1 {m n : ℕ} (j : Fin n) : Thm42Vert m n := ⟨1, j⟩
private abbrev mkPart2 {m n : ℕ} (j : Fin n) : Thm42Vert m n := ⟨2, j⟩

private def thm42OrdColor {m n : ℕ} (hn : 2 ≤ n) (code : Fin m → BitPairWord (n / 2)) :
    Thm42Vert m n → Thm42Vert m n → Fin 2
  | ⟨0, i⟩, ⟨1, j⟩ => (code i (bucketIndex hn j)).1
  | ⟨0, i⟩, ⟨2, j⟩ => (code i (bucketIndex hn j)).2
  | ⟨1, j⟩, ⟨0, i⟩ => (code i (bucketIndex hn j)).1
  | ⟨1, j₁⟩, ⟨2, j₂⟩ => if (j₁ : Fin n).val = (j₂ : Fin n).val then 0 else 1
  | ⟨2, j⟩, ⟨0, i⟩ => (code i (bucketIndex hn j)).2
  | ⟨2, j₁⟩, ⟨1, j₂⟩ => if (j₂ : Fin n).val = (j₁ : Fin n).val then 0 else 1
  | _, _ => 0

private lemma thm42OrdColor_symm {m n : ℕ} (hn : 2 ≤ n) (code : Fin m → BitPairWord (n / 2))
    (u v : Thm42Vert m n) : thm42OrdColor hn code u v = thm42OrdColor hn code v u := by
  rcases u with ⟨iu, xu⟩
  rcases v with ⟨iv, xv⟩
  fin_cases iu <;> fin_cases iv <;> simp [thm42OrdColor]

private def thm42Coloring {m n : ℕ} (hn : 2 ≤ n) (code : Fin m → BitPairWord (n / 2)) :
    Sym2 (Thm42Vert m n) → Fin 2 :=
  Sym2.lift ⟨thm42OrdColor hn code, thm42OrdColor_symm hn code⟩

private lemma thm42Coloring_p0_p1 {m n : ℕ} (hn : 2 ≤ n) (code : Fin m → BitPairWord (n / 2))
    (i : Fin m) (j : Fin n) :
    thm42Coloring hn code s(mkPart0 i, mkPart1 j) = (code i (bucketIndex hn j)).1 := rfl

private lemma thm42Coloring_p0_p2 {m n : ℕ} (hn : 2 ≤ n) (code : Fin m → BitPairWord (n / 2))
    (i : Fin m) (j : Fin n) :
    thm42Coloring hn code s(mkPart0 i, mkPart2 j) = (code i (bucketIndex hn j)).2 := rfl

private lemma thm42Coloring_p1_p2 {m n : ℕ} (hn : 2 ≤ n) (code : Fin m → BitPairWord (n / 2))
    (j₁ j₂ : Fin n) :
    thm42Coloring hn code s(mkPart1 j₁, mkPart2 j₂) = if j₁ = j₂ then 0 else 1 := by
  change (if j₁.val = j₂.val then (0 : Fin 2) else 1) = if j₁ = j₂ then 0 else 1
  simp only [Fin.ext_iff]

private lemma thm42_p1_p1 {m n : ℕ} (hn : 2 ≤ n) (code : Fin m → BitPairWord (n / 2))
    {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂) :
    ∃ P : Fin 2 → (completeMultipartiteGraph ![Fin m, Fin n, Fin n]).Walk
        (mkPart1 j₁) (mkPart1 j₂),
      Function.Injective P ∧ (∀ t, (P t).IsPath) ∧
      (∀ t, (P t).IsRainbow
        (EdgeLabeling.ofSym2 (completeMultipartiteGraph ![Fin m, Fin n, Fin n])
          (thm42Coloring hn code))) ∧
      Pairwise fun s t ↦ (P s).InternallyDisjoint (P t) := by
  refine twoStepPairWitness (u := mkPart1 j₁) (v := mkPart1 j₂)
    (w₀ := mkPart2 j₁) (w₁ := mkPart2 j₂)
    (fun h ↦ hj (Sigma.mk.inj_iff.mp h).2.eq)
    (fun h ↦ hj (Sigma.mk.inj_iff.mp h).2.eq)
    (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) ?_ ?_
  · rw [thm42Coloring_p1_p2, Sym2.eq_swap, thm42Coloring_p1_p2]
    simp [hj.symm]
  · rw [thm42Coloring_p1_p2, Sym2.eq_swap, thm42Coloring_p1_p2]
    simp [hj]

private lemma thm42_p2_p2 {m n : ℕ} (hn : 2 ≤ n) (code : Fin m → BitPairWord (n / 2))
    {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂) :
    ∃ P : Fin 2 → (completeMultipartiteGraph ![Fin m, Fin n, Fin n]).Walk
        (mkPart2 j₁) (mkPart2 j₂),
      Function.Injective P ∧ (∀ t, (P t).IsPath) ∧
      (∀ t, (P t).IsRainbow
        (EdgeLabeling.ofSym2 (completeMultipartiteGraph ![Fin m, Fin n, Fin n])
          (thm42Coloring hn code))) ∧
      Pairwise fun s t ↦ (P s).InternallyDisjoint (P t) := by
  refine twoStepPairWitness (u := mkPart2 j₁) (v := mkPart2 j₂)
    (w₀ := mkPart1 j₁) (w₁ := mkPart1 j₂)
    (fun h ↦ hj (Sigma.mk.inj_iff.mp h).2.eq)
    (fun h ↦ hj (Sigma.mk.inj_iff.mp h).2.eq)
    (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) ?_ ?_
  · rw [Sym2.eq_swap, thm42Coloring_p1_p2, thm42Coloring_p1_p2]
    simp [hj]
  · rw [Sym2.eq_swap, thm42Coloring_p1_p2, thm42Coloring_p1_p2]
    simp [hj.symm]

private lemma thm42_p1_p2 {m n : ℕ} (hn : 2 ≤ n) (hm_lo : 1 ≤ m)
    {code : Fin m → BitPairWord (n / 2)} (hcode0 : code ⟨0, hm_lo⟩ = defaultBitPairWord (n / 2))
    (j₁ j₂ : Fin n) :
    ∃ P : Fin 2 → (completeMultipartiteGraph ![Fin m, Fin n, Fin n]).Walk
        (mkPart1 j₁) (mkPart2 j₂),
      Function.Injective P ∧ (∀ t, (P t).IsPath) ∧
      (∀ t, (P t).IsRainbow
        (EdgeLabeling.ofSym2 (completeMultipartiteGraph ![Fin m, Fin n, Fin n])
          (thm42Coloring hn code))) ∧
      Pairwise fun s t ↦ (P s).InternallyDisjoint (P t) := by
  refine edgeAndTwoStepWitness (w := mkPart0 ⟨0, hm_lo⟩)
    (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) ?_
  rw [Sym2.eq_swap, thm42Coloring_p0_p1, thm42Coloring_p0_p2, hcode0]
  simp [defaultBitPairWord]

private lemma thm42_p0_p1 {m n : ℕ} (hn : 2 ≤ n) (code : Fin m → BitPairWord (n / 2))
    (i : Fin m) (j : Fin n) :
    ∃ P : Fin 2 → (completeMultipartiteGraph ![Fin m, Fin n, Fin n]).Walk
        (mkPart0 i) (mkPart1 j),
      Function.Injective P ∧ (∀ t, (P t).IsPath) ∧
      (∀ t, (P t).IsRainbow
        (EdgeLabeling.ofSym2 (completeMultipartiteGraph ![Fin m, Fin n, Fin n])
          (thm42Coloring hn code))) ∧
      Pairwise fun s t ↦ (P s).InternallyDisjoint (P t) := by
  let t := bucketIndex hn j
  obtain ⟨j', hj'_ne, hj'_eq⟩ := exists_ne_bucketIndex_eq hn j
  by_cases hbit : (code i t).2 = 0
  · refine edgeAndTwoStepWitness (w := mkPart2 j')
      (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) ?_
    rw [thm42Coloring_p0_p2, Sym2.eq_swap, thm42Coloring_p1_p2, hj'_eq]
    simp [t, hbit, hj'_ne.symm]
  · refine edgeAndTwoStepWitness (w := mkPart2 j)
      (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) ?_
    have hbit1 : (code i t).2 = 1 := by
      have := (code i t).2.isLt
      have : (code i t).2.val ≠ 0 := fun h ↦ hbit (Fin.ext h)
      exact Fin.ext (by omega)
    rw [thm42Coloring_p0_p2, Sym2.eq_swap, thm42Coloring_p1_p2]
    simp [t, hbit1]

private lemma thm42_p0_p2 {m n : ℕ} (hn : 2 ≤ n) (code : Fin m → BitPairWord (n / 2))
    (i : Fin m) (j : Fin n) :
    ∃ P : Fin 2 → (completeMultipartiteGraph ![Fin m, Fin n, Fin n]).Walk
        (mkPart0 i) (mkPart2 j),
      Function.Injective P ∧ (∀ t, (P t).IsPath) ∧
      (∀ t, (P t).IsRainbow
        (EdgeLabeling.ofSym2 (completeMultipartiteGraph ![Fin m, Fin n, Fin n])
          (thm42Coloring hn code))) ∧
      Pairwise fun s t ↦ (P s).InternallyDisjoint (P t) := by
  let t := bucketIndex hn j
  obtain ⟨j', hj'_ne, hj'_eq⟩ := exists_ne_bucketIndex_eq hn j
  by_cases hbit : (code i t).1 = 0
  · refine edgeAndTwoStepWitness (w := mkPart1 j')
      (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) ?_
    rw [thm42Coloring_p0_p1, thm42Coloring_p1_p2, hj'_eq]
    simp [t, hbit, hj'_ne]
  · refine edgeAndTwoStepWitness (w := mkPart1 j)
      (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) ?_
    have hbit1 : (code i t).1 = 1 := by
      have := (code i t).1.isLt
      have : (code i t).1.val ≠ 0 := fun h ↦ hbit (Fin.ext h)
      exact Fin.ext (by omega)
    rw [thm42Coloring_p0_p1, thm42Coloring_p1_p2]
    simp [t, hbit1]

private lemma thm42_p0_p0 {m n : ℕ} (hn : 2 ≤ n) {code : Fin m ↪ BitPairWord (n / 2)}
    {i₁ i₂ : Fin m} (hi : i₁ ≠ i₂) :
    ∃ P : Fin 2 → (completeMultipartiteGraph ![Fin m, Fin n, Fin n]).Walk
        (mkPart0 i₁) (mkPart0 i₂),
      Function.Injective P ∧ (∀ t, (P t).IsPath) ∧
      (∀ t, (P t).IsRainbow
        (EdgeLabeling.ofSym2 (completeMultipartiteGraph ![Fin m, Fin n, Fin n])
          (thm42Coloring hn code))) ∧
      Pairwise fun s t ↦ (P s).InternallyDisjoint (P t) := by
  have hne : code i₁ ≠ code i₂ := code.injective.ne hi
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
  have huv : (mkPart0 i₁ : Thm42Vert m n) ≠ mkPart0 i₂ :=
    fun h ↦ hi (Sigma.mk.inj_iff.mp h).2.eq
  by_cases hfst : (code i₁ t).1 ≠ (code i₂ t).1
  · refine twoStepPairWitness (w₀ := mkPart1 (evenPairVertex t))
      (w₁ := mkPart1 (oddPairVertex t)) huv
      (fun h ↦ evenPairVertex_ne_oddPairVertex t (Sigma.mk.inj_iff.mp h).2.eq)
      (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) ?_ ?_
    · rw [thm42Coloring_p0_p1, Sym2.eq_swap, thm42Coloring_p0_p1, bucketIndex_evenPairVertex]
      exact hfst
    · rw [thm42Coloring_p0_p1, Sym2.eq_swap, thm42Coloring_p0_p1, bucketIndex_oddPairVertex]
      exact hfst
  · have hsnd : (code i₁ t).2 ≠ (code i₂ t).2 := fun h ↦
      ht (Prod.ext (not_not.mp hfst) h)
    refine twoStepPairWitness (w₀ := mkPart2 (evenPairVertex t))
      (w₁ := mkPart2 (oddPairVertex t)) huv
      (fun h ↦ evenPairVertex_ne_oddPairVertex t (Sigma.mk.inj_iff.mp h).2.eq)
      (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) ?_ ?_
    · rw [thm42Coloring_p0_p2, Sym2.eq_swap, thm42Coloring_p0_p2, bucketIndex_evenPairVertex]
      exact hsnd
    · rw [thm42Coloring_p0_p2, Sym2.eq_swap, thm42Coloring_p0_p2, bucketIndex_oddPairVertex]
      exact hsnd

private lemma isRainbowKConnectedColoring_thm42 {m n : ℕ} (hn : 2 ≤ n) (hm_lo : 1 ≤ m)
    {code : Fin m ↪ BitPairWord (n / 2)}
    (hcode0 : code ⟨0, hm_lo⟩ = defaultBitPairWord (n / 2)) :
    (completeMultipartiteGraph ![Fin m, Fin n, Fin n]).IsRainbowKConnectedColoring 2
      (EdgeLabeling.ofSym2 (completeMultipartiteGraph ![Fin m, Fin n, Fin n])
        (thm42Coloring hn code)) := by
  intro u v huv
  rcases u with ⟨iu, xu⟩
  rcases v with ⟨iv, xv⟩
  fin_cases iu <;> fin_cases iv
  · exact thm42_p0_p0 hn (fun h ↦ huv (by subst h; rfl))
  · exact thm42_p0_p1 hn code xu xv
  · exact thm42_p0_p2 hn code xu xv
  · exact exists_injective_isPath_isRainbow_internallyDisjoint_symm (thm42_p0_p1 hn code xv xu)
  · exact thm42_p1_p1 hn code (fun h ↦ huv (by subst h; rfl))
  · exact thm42_p1_p2 hn hm_lo hcode0 xu xv
  · exact exists_injective_isPath_isRainbow_internallyDisjoint_symm (thm42_p0_p2 hn code xv xu)
  · exact exists_injective_isPath_isRainbow_internallyDisjoint_symm
      (thm42_p1_p2 hn hm_lo hcode0 xv xu)
  · exact thm42_p2_p2 hn code (fun h ↦ huv (by subst h; rfl))

/-- For all integers `n ≥ 2` and `1 ≤ m ≤ 4 ^ (n / 2)`, the complete tripartite graph
$K_{m, n, n}$ has rainbow `2`-connection number `2`:
`(completeMultipartiteGraph ![Fin m, Fin n, Fin n]).rainbowKConnectionNumber 2 = 2`. -/
theorem rainbowKConnectionNumber_completeMultipartiteGraph_three_eq_two {m n : ℕ} (hn : 2 ≤ n)
    (hm_lo : 1 ≤ m) (hm_hi : m ≤ 4 ^ (n / 2)) :
    (completeMultipartiteGraph ![Fin m, Fin n, Fin n]).rainbowKConnectionNumber 2 = 2 := by
  have hnt : Nontrivial (Thm42Vert m n) :=
    ⟨⟨mkPart0 ⟨0, hm_lo⟩, mkPart1 ⟨0, by omega⟩, fun h ↦ by cases h⟩⟩
  refine le_antisymm ?_ (two_le_rainbowKConnectionNumber (by decide))
  obtain ⟨code, hcode0⟩ := exists_bitPairCode hm_lo hm_hi
  exact (isRainbowKConnectedColoring_thm42 hn hm_lo hcode0).rainbowKConnectionNumber_le.trans_eq
    (by simp)

end Theorem42

section Theorem43

private def oddZeroWord : Fin 8 → Fin 4 → Fin 2
  | 0 => ![0, 1, 1, 1]
  | 1 => ![1, 0, 1, 1]
  | 2 => ![1, 1, 0, 1]
  | 3 => ![1, 1, 1, 0]
  | 4 => ![1, 0, 0, 0]
  | 5 => ![0, 1, 0, 0]
  | 6 => ![0, 0, 1, 0]
  | 7 => ![0, 0, 0, 1]

private lemma oddZeroWord_exists_one_right (i : Fin 8) : ∃ j : Fin 4, oddZeroWord i j = 1 := by
  fin_cases i <;> decide

private lemma oddZeroWord_exists_one_left (j : Fin 4) : ∃ i : Fin 8, oddZeroWord i j = 1 := by
  fin_cases j <;> decide

private lemma oddZeroWord_exists_ne_col {j₁ j₂ : Fin 4} (hj : j₁ ≠ j₂) :
    ∃ i : Fin 8, oddZeroWord i j₁ ≠ oddZeroWord i j₂ := by
  fin_cases j₁ <;> fin_cases j₂
  all_goals first | exact (hj rfl).elim | decide

private lemma oddZeroWord_exists_two_ne_row {i₁ i₂ : Fin 8} (hi : i₁ ≠ i₂) :
    ∃ j₁ j₂ : Fin 4, j₁ ≠ j₂ ∧
      oddZeroWord i₁ j₁ ≠ oddZeroWord i₂ j₁ ∧ oddZeroWord i₁ j₂ ≠ oddZeroWord i₂ j₂ := by
  fin_cases i₁ <;> fin_cases i₂
  all_goals first | exact (hi rfl).elim | decide

private abbrev Thm43Vert := Σ i : Fin 3, ![Fin 2, Fin 4, Fin 16] i

private abbrev mkA (i : Fin 2) : Thm43Vert := ⟨0, i⟩
private abbrev mkB (j : Fin 4) : Thm43Vert := ⟨1, j⟩
private abbrev mkC (r : Fin 16) : Thm43Vert := ⟨2, r⟩

private def cSide (r : Fin 16) : Fin 2 := ⟨r.val / 8, by omega⟩
private def cIdx (r : Fin 16) : Fin 8 := ⟨r.val % 8, Nat.mod_lt _ (by decide)⟩

private def mkCFrom (s : Fin 2) (k : Fin 8) : Fin 16 := ⟨8 * s.val + k.val, by omega⟩

private lemma cSide_mkCFrom (s : Fin 2) (k : Fin 8) : cSide (mkCFrom s k) = s := by
  ext; simp [cSide, mkCFrom]; omega

private lemma cIdx_mkCFrom (s : Fin 2) (k : Fin 8) : cIdx (mkCFrom s k) = k := by
  ext; simp [cIdx, mkCFrom]

private lemma eq_of_cSide_eq_of_cIdx_eq {r₁ r₂ : Fin 16} (hs : cSide r₁ = cSide r₂)
    (hk : cIdx r₁ = cIdx r₂) : r₁ = r₂ := by
  have hs' := congrArg Fin.val hs
  have hk' := congrArg Fin.val hk
  simp only [cSide, cIdx] at hs' hk'
  ext; omega

private def thm43OrdColor : Thm43Vert → Thm43Vert → Fin 2
  | ⟨0, i⟩, ⟨2, r⟩ => if (i : Fin 2).val = (cSide r).val then 0 else 1
  | ⟨1, j⟩, ⟨2, r⟩ => oddZeroWord (cIdx r) j
  | ⟨2, r⟩, ⟨0, i⟩ => if (i : Fin 2).val = (cSide r).val then 0 else 1
  | ⟨2, r⟩, ⟨1, j⟩ => oddZeroWord (cIdx r) j
  | _, _ => 0

private lemma thm43OrdColor_symm (u v : Thm43Vert) : thm43OrdColor u v = thm43OrdColor v u := by
  rcases u with ⟨iu, xu⟩
  rcases v with ⟨iv, xv⟩
  fin_cases iu <;> fin_cases iv <;> simp [thm43OrdColor]

private def thm43Coloring : Sym2 Thm43Vert → Fin 2 :=
  Sym2.lift ⟨thm43OrdColor, thm43OrdColor_symm⟩

private lemma thm43Coloring_a_b (i : Fin 2) (j : Fin 4) :
    thm43Coloring s(mkA i, mkB j) = 0 := rfl

private lemma thm43Coloring_a_c (i : Fin 2) (r : Fin 16) :
    thm43Coloring s(mkA i, mkC r) = if i = cSide r then 0 else 1 := by
  change (if i.val = (cSide r).val then (0 : Fin 2) else 1) = if i = cSide r then 0 else 1
  simp only [Fin.ext_iff]

private lemma thm43Coloring_b_c (j : Fin 4) (r : Fin 16) :
    thm43Coloring s(mkB j, mkC r) = oddZeroWord (cIdx r) j := rfl

private lemma thm43_a_a {i₁ i₂ : Fin 2} (hi : i₁ ≠ i₂) :
    ∃ P : Fin 2 → (completeMultipartiteGraph ![Fin 2, Fin 4, Fin 16]).Walk
        (mkA i₁) (mkA i₂),
      Function.Injective P ∧ (∀ t, (P t).IsPath) ∧
      (∀ t, (P t).IsRainbow
        (EdgeLabeling.ofSym2 (completeMultipartiteGraph ![Fin 2, Fin 4, Fin 16])
          thm43Coloring)) ∧
      Pairwise fun s t ↦ (P s).InternallyDisjoint (P t) := by
  refine twoStepPairWitness (w₀ := mkC 0) (w₁ := mkC 1)
    (fun h ↦ hi (Sigma.mk.inj_iff.mp h).2.eq)
    (fun h ↦ by cases h)
    (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) ?_ ?_
  · rw [thm43Coloring_a_c, Sym2.eq_swap, thm43Coloring_a_c]
    fin_cases i₁ <;> fin_cases i₂ <;> first | exact (hi rfl).elim | decide
  · rw [thm43Coloring_a_c, Sym2.eq_swap, thm43Coloring_a_c]
    fin_cases i₁ <;> fin_cases i₂ <;> first | exact (hi rfl).elim | decide

private lemma thm43_a_b (i : Fin 2) (j : Fin 4) :
    ∃ P : Fin 2 → (completeMultipartiteGraph ![Fin 2, Fin 4, Fin 16]).Walk
        (mkA i) (mkB j),
      Function.Injective P ∧ (∀ t, (P t).IsPath) ∧
      (∀ t, (P t).IsRainbow
        (EdgeLabeling.ofSym2 (completeMultipartiteGraph ![Fin 2, Fin 4, Fin 16])
          thm43Coloring)) ∧
      Pairwise fun s t ↦ (P s).InternallyDisjoint (P t) := by
  obtain ⟨k, hk⟩ := oddZeroWord_exists_one_left j
  refine edgeAndTwoStepWitness (w := mkC (mkCFrom i k))
    (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) ?_
  rw [thm43Coloring_a_c, Sym2.eq_swap, thm43Coloring_b_c, cSide_mkCFrom, cIdx_mkCFrom, hk]
  simp

private lemma thm43_a_c (i : Fin 2) (r : Fin 16) :
    ∃ P : Fin 2 → (completeMultipartiteGraph ![Fin 2, Fin 4, Fin 16]).Walk
        (mkA i) (mkC r),
      Function.Injective P ∧ (∀ t, (P t).IsPath) ∧
      (∀ t, (P t).IsRainbow
        (EdgeLabeling.ofSym2 (completeMultipartiteGraph ![Fin 2, Fin 4, Fin 16])
          thm43Coloring)) ∧
      Pairwise fun s t ↦ (P s).InternallyDisjoint (P t) := by
  obtain ⟨j, hj⟩ := oddZeroWord_exists_one_right (cIdx r)
  refine edgeAndTwoStepWitness (w := mkB j)
    (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) ?_
  rw [thm43Coloring_a_b, thm43Coloring_b_c, hj]
  decide

private lemma thm43_b_c (j : Fin 4) (r : Fin 16) :
    ∃ P : Fin 2 → (completeMultipartiteGraph ![Fin 2, Fin 4, Fin 16]).Walk
        (mkB j) (mkC r),
      Function.Injective P ∧ (∀ t, (P t).IsPath) ∧
      (∀ t, (P t).IsRainbow
        (EdgeLabeling.ofSym2 (completeMultipartiteGraph ![Fin 2, Fin 4, Fin 16])
          thm43Coloring)) ∧
      Pairwise fun s t ↦ (P s).InternallyDisjoint (P t) := by
  let i : Fin 2 := ⟨1 - (cSide r).val, by omega⟩
  have hi : i ≠ cSide r := by
    intro h
    have hv := congrArg Fin.val h
    simp only [i] at hv
    have := (cSide r).isLt
    omega
  refine edgeAndTwoStepWitness (w := mkA i)
    (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) ?_
  rw [Sym2.eq_swap, thm43Coloring_a_b, thm43Coloring_a_c]
  simp [hi]

private lemma thm43_b_b {j₁ j₂ : Fin 4} (hj : j₁ ≠ j₂) :
    ∃ P : Fin 2 → (completeMultipartiteGraph ![Fin 2, Fin 4, Fin 16]).Walk
        (mkB j₁) (mkB j₂),
      Function.Injective P ∧ (∀ t, (P t).IsPath) ∧
      (∀ t, (P t).IsRainbow
        (EdgeLabeling.ofSym2 (completeMultipartiteGraph ![Fin 2, Fin 4, Fin 16])
          thm43Coloring)) ∧
      Pairwise fun s t ↦ (P s).InternallyDisjoint (P t) := by
  obtain ⟨k, hk⟩ := oddZeroWord_exists_ne_col hj
  let r₀ := mkCFrom 0 k
  let r₁ := mkCFrom 1 k
  have hr : r₀ ≠ r₁ := by
    intro h
    have hs := congrArg cSide h
    rw [cSide_mkCFrom, cSide_mkCFrom] at hs
    exact absurd hs (by decide)
  refine twoStepPairWitness (w₀ := mkC r₀) (w₁ := mkC r₁)
    (fun h ↦ hj (Sigma.mk.inj_iff.mp h).2.eq)
    (fun h ↦ hr (Sigma.mk.inj_iff.mp h).2.eq)
    (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) ?_ ?_
  · rw [thm43Coloring_b_c, Sym2.eq_swap, thm43Coloring_b_c]
    simpa [r₀, cIdx_mkCFrom] using hk
  · rw [thm43Coloring_b_c, Sym2.eq_swap, thm43Coloring_b_c]
    simpa [r₁, cIdx_mkCFrom] using hk

private lemma thm43_c_c {r₁ r₂ : Fin 16} (hr : r₁ ≠ r₂) :
    ∃ P : Fin 2 → (completeMultipartiteGraph ![Fin 2, Fin 4, Fin 16]).Walk
        (mkC r₁) (mkC r₂),
      Function.Injective P ∧ (∀ t, (P t).IsPath) ∧
      (∀ t, (P t).IsRainbow
        (EdgeLabeling.ofSym2 (completeMultipartiteGraph ![Fin 2, Fin 4, Fin 16])
          thm43Coloring)) ∧
      Pairwise fun s t ↦ (P s).InternallyDisjoint (P t) := by
  have huv : (mkC r₁ : Thm43Vert) ≠ mkC r₂ := fun h ↦ hr (Sigma.mk.inj_iff.mp h).2.eq
  by_cases hside : cSide r₁ ≠ cSide r₂
  · refine twoStepPairWitness (w₀ := mkA 0) (w₁ := mkA 1) huv
      (fun h ↦ by cases h)
      (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) ?_ ?_
    · rw [Sym2.eq_swap, thm43Coloring_a_c, thm43Coloring_a_c]
      generalize hs1 : cSide r₁ = s₁
      generalize hs2 : cSide r₂ = s₂
      fin_cases s₁ <;> fin_cases s₂ <;> simp_all
    · rw [Sym2.eq_swap, thm43Coloring_a_c, thm43Coloring_a_c]
      generalize hs1 : cSide r₁ = s₁
      generalize hs2 : cSide r₂ = s₂
      fin_cases s₁ <;> fin_cases s₂ <;> simp_all
  · have hidx : cIdx r₁ ≠ cIdx r₂ := fun h ↦
      hr (eq_of_cSide_eq_of_cIdx_eq (not_not.mp hside) h)
    obtain ⟨j₁, j₂, hj, hk1, hk2⟩ := oddZeroWord_exists_two_ne_row hidx
    refine twoStepPairWitness (w₀ := mkB j₁) (w₁ := mkB j₂) huv
      (fun h ↦ hj (Sigma.mk.inj_iff.mp h).2.eq)
      (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) (cmpAdj (by decide)) ?_ ?_
    · rw [Sym2.eq_swap, thm43Coloring_b_c, thm43Coloring_b_c]
      exact hk1
    · rw [Sym2.eq_swap, thm43Coloring_b_c, thm43Coloring_b_c]
      exact hk2

private lemma isRainbowKConnectedColoring_thm43 :
    (completeMultipartiteGraph ![Fin 2, Fin 4, Fin 16]).IsRainbowKConnectedColoring 2
      (EdgeLabeling.ofSym2 (completeMultipartiteGraph ![Fin 2, Fin 4, Fin 16]) thm43Coloring) := by
  intro u v huv
  rcases u with ⟨iu, xu⟩
  rcases v with ⟨iv, xv⟩
  fin_cases iu <;> fin_cases iv
  · exact thm43_a_a (fun h ↦ huv (by subst h; rfl))
  · exact thm43_a_b xu xv
  · exact thm43_a_c xu xv
  · exact exists_injective_isPath_isRainbow_internallyDisjoint_symm (thm43_a_b xv xu)
  · exact thm43_b_b (fun h ↦ huv (by subst h; rfl))
  · exact thm43_b_c xu xv
  · exact exists_injective_isPath_isRainbow_internallyDisjoint_symm (thm43_a_c xv xu)
  · exact exists_injective_isPath_isRainbow_internallyDisjoint_symm (thm43_b_c xv xu)
  · exact thm43_c_c (fun h ↦ huv (by subst h; rfl))

/-- The complete tripartite graph $K_{2, 4, 16}$ has rainbow `2`-connection number `2`:
`(completeMultipartiteGraph ![Fin 2, Fin 4, Fin 16]).rainbowKConnectionNumber 2 = 2`. -/
theorem rainbowKConnectionNumber_completeMultipartiteGraph_two_four_sixteen :
    (completeMultipartiteGraph ![Fin 2, Fin 4, Fin 16]).rainbowKConnectionNumber 2 = 2 := by
  have hnt : Nontrivial Thm43Vert := ⟨⟨mkA 0, mkB 0, fun h ↦ by cases h⟩⟩
  refine le_antisymm ?_ (two_le_rainbowKConnectionNumber (by decide))
  exact isRainbowKConnectedColoring_thm43.rainbowKConnectionNumber_le.trans_eq (by simp)

end Theorem43

end Papers.arxiv_2210_12291
