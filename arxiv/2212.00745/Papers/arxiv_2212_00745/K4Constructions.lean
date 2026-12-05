module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teeradej Kittipassorn, Thanaporn Sumalroj,
   "Multithreshold multipartite graphs with small parts", arXiv:2212.00745,
   https://arxiv.org/abs/2212.00745, DOI: https://doi.org/10.1016/j.disc.2024.113979. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.LinearIndependent.RealInterval
public import Papers.arxiv_2212_00745.IntervalSeparation
public import Papers.arxiv_2212_00745.K4Bounds
public import Papers.arxiv_2212_00745.K4Lifting
public import Papers.arxiv_2212_00745.K4Separation

import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Multithreshold Constructions for `nK_4` and `K_{n×4}`

Explicit upper-bound threshold constructions on disjoint unions of `K_4`
(`(completeEquipartiteGraph n 4)ᶜ`) and complete 4-partite equipartite graphs
(`completeEquipartiteGraph n 4`) from `(A, B)` and `(A, B, ε)` vertex rank assignments, proved
under standard Lean axioms for Kittipassorn and Sumalroj, *Multithreshold multipartite graphs with
small parts* (`arXiv:2212.00745`, `main.tex`).

## Main declarations

* `Papers.arxiv_2212_00745.isKThresholdGraph_compl_four_even_abSize`,
  `Papers.arxiv_2212_00745.isKThresholdGraph_compl_four_even_abEpsSize`,
  `Papers.arxiv_2212_00745.isKThresholdGraph_compl_four_even_of_le`
* `Papers.arxiv_2212_00745.isKThresholdGraph_compl_four_odd_abSize`,
  `Papers.arxiv_2212_00745.isKThresholdGraph_compl_four_odd_abEpsSize`,
  `Papers.arxiv_2212_00745.isKThresholdGraph_compl_four_odd`
* `Papers.arxiv_2212_00745.isKThresholdGraph_completeEquipartite_four_even_abSize`,
  `Papers.arxiv_2212_00745.isKThresholdGraph_completeEquipartite_four_even_abEpsSize`,
  `Papers.arxiv_2212_00745.isKThresholdGraph_completeEquipartite_four_even`

## Source correspondence

* `main.tex` (`arXiv:2212.00745`):
  - Upper-bound constructions for `Θ(nK_4) ≤ 2m` and `Θ(t_{m-1} K_4) ≤ 2m - 1` in the proof of
    Theorem `\label{Main theorem K4}` `(ii)` (L1459–1591) —
    `Papers.arxiv_2212_00745.isKThresholdGraph_compl_four_even_abSize`,
    `Papers.arxiv_2212_00745.isKThresholdGraph_compl_four_even_abEpsSize`,
    `Papers.arxiv_2212_00745.isKThresholdGraph_compl_four_even_of_le`,
    `Papers.arxiv_2212_00745.isKThresholdGraph_compl_four_odd_abSize`,
    `Papers.arxiv_2212_00745.isKThresholdGraph_compl_four_odd_abEpsSize`,
    `Papers.arxiv_2212_00745.isKThresholdGraph_compl_four_odd`.
  - Upper-bound constructions for `Θ(K_{s_{m-1}×4}) ≤ 2m` in the proof of
    Theorem `\label{Main theorem K4}` `(i)` (L1627–1710) —
    `Papers.arxiv_2212_00745.isKThresholdGraph_completeEquipartite_four_even_abSize`,
    `Papers.arxiv_2212_00745.isKThresholdGraph_completeEquipartite_four_even_abEpsSize`,
    `Papers.arxiv_2212_00745.isKThresholdGraph_completeEquipartite_four_even`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_00745

open SimpleGraph

section Helpers

private lemma linearIndependent_rat_mul {S : ℕ} {v : Fin S → ℝ} (hv : LinearIndependent ℚ v)
    {q : Fin S → ℚ} (hq : ∀ t, q t ≠ 0) :
    LinearIndependent ℚ (fun t ↦ (q t : ℝ) * v t) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg t ↦ ?_
  have hg' : ∑ s : Fin S, (g s * q s) • v s = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Rat.smul_def, Rat.cast_mul, mul_assoc]
  have h0 := Fintype.linearIndependent_iff.mp hv (fun s ↦ g s * q s) hg' t
  exact (mul_eq_zero.mp h0).resolve_right (hq t)

private lemma exists_linIndep_mem_Ioo_two_three (S : ℕ) :
    ∃ v : Fin S → ℝ, LinearIndependent ℚ v ∧ ∀ t, v t ∈ Set.Ioo (2 : ℝ) 3 := by
  obtain ⟨v, _, hv_li, hv_mem⟩ :=
    Real.exists_strictMono_linearIndependent_mem_Ioo ℚ S (by norm_num : (2 : ℝ) < 3)
  exact ⟨v, hv_li, hv_mem⟩

private lemma exists_scaled_ab_params (K : ℕ) (qLast : ℚ) (hqLast : qLast ≠ 0) :
    ∃ (N : ℝ) (a b : Fin (K + 1) → ℝ) (vLast : ℝ),
      LinearIndependent ℚ (Fin.cons N a : Fin (K + 2) → ℝ) ∧
      (∀ i, b i = N - a i) ∧
      N ∈ Set.Ioo (4 : ℝ) 6 ∧
      (∀ i : Fin K, a i.castSucc ∈ Set.Ioo (2 : ℝ) 3 ∧ b i.castSucc ∈ Set.Ioo (1 : ℝ) 4) ∧
      vLast ∈ Set.Ioo (2 : ℝ) 3 ∧
      a (Fin.last K) = (qLast : ℝ) * vLast := by
  obtain ⟨v, hv_li, hv_mem⟩ := exists_linIndep_mem_Ioo_two_three (K + 2)
  let q : Fin (K + 2) → ℚ := Fin.cons 2 (Fin.lastCases qLast (fun _ : Fin K ↦ 1))
  have hq : ∀ t : Fin (K + 2), q t ≠ 0 := by
    intro t
    cases t using Fin.cases with
    | zero => norm_num [q]
    | succ s =>
      cases s using Fin.lastCases with
      | last => simpa [q] using hqLast
      | cast i => norm_num [q]
  let w : Fin (K + 2) → ℝ := fun t ↦ (q t : ℝ) * v t
  have hw_li : LinearIndependent ℚ w := linearIndependent_rat_mul hv_li hq
  let N : ℝ := w 0
  let a : Fin (K + 1) → ℝ := fun s ↦ w s.succ
  let b : Fin (K + 1) → ℝ := fun s ↦ N - a s
  have hcons : (Fin.cons N a : Fin (K + 2) → ℝ) = w := by
    ext t; cases t using Fin.cases <;> rfl
  have hN : N ∈ Set.Ioo (4 : ℝ) 6 := by
    have hv0 := hv_mem 0
    simp only [N, w, q, Fin.cons_zero, Rat.cast_ofNat, Set.mem_Ioo] at hv0 ⊢
    exact ⟨by linarith, by linarith⟩
  refine ⟨N, a, b, v (Fin.last K).succ, hcons ▸ hw_li, fun _ ↦ rfl, hN, fun i ↦ ?_,
    hv_mem (Fin.last K).succ, ?_⟩
  · have hvi := hv_mem i.castSucc.succ
    have hai : a i.castSucc = v i.castSucc.succ := by simp [a, w, q]
    refine ⟨?_, ?_⟩
    · simpa [hai] using hvi
    · simp only [b, hai, Set.mem_Ioo] at hN hvi ⊢
      exact ⟨by linarith, by linarith⟩
  · simp [a, w, q]

private def complEquipartiteEmb {n₁ n₂ : ℕ} (f : Fin n₁ ↪ Fin n₂) :
    (completeEquipartiteGraph n₁ 4)ᶜ ↪g (completeEquipartiteGraph n₂ 4)ᶜ where
  toFun := fun u ↦ (f u.1, u.2)
  inj' := fun _ _ h ↦ Prod.ext (f.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  map_rel_iff' {u v} := by
    change ((completeEquipartiteGraph n₂ 4)ᶜ).Adj (f u.1, u.2) (f v.1, v.2) ↔
      ((completeEquipartiteGraph n₁ 4)ᶜ).Adj u v
    simp only [compl_adj, ne_eq, Prod.ext_iff, completeEquipartiteGraph_adj, f.injective.eq_iff]

private def finSnocEmbFun {S S' : ℕ} (e : Fin S ↪ Fin S') (x : Fin S') : Fin (S + 1) → Fin S' :=
  Fin.lastCases x e

private def finSnocEmb {S S' : ℕ} (e : Fin S ↪ Fin S') (x : Fin S') (hx : x ∉ Set.range e) :
    Fin (S + 1) ↪ Fin S' where
  toFun := finSnocEmbFun e x
  inj' i j hij := by
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [finSnocEmbFun, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
        exact absurd ⟨j, hij.symm⟩ hx
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        simp only [finSnocEmbFun, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
        exact absurd ⟨i, hij⟩ hx
      | cast j =>
        simp only [finSnocEmbFun, Fin.lastCases_castSucc] at hij
        exact congrArg Fin.castSucc (e.injective hij)

private lemma finSnocEmb_cases {S S' : ℕ} (e : Fin S ↪ Fin S') (x : Fin S')
    (hx : x ∉ Set.range e) (p : Fin (S + 1)) :
    finSnocEmb e x hx p = x ∨ ∃ q : Fin S, finSnocEmb e x hx p = e q := by
  cases p using Fin.lastCases with
  | last =>
    refine Or.inl ?_
    change finSnocEmbFun e x (Fin.last S) = x
    simp [finSnocEmbFun]
  | cast q =>
    refine Or.inr ⟨q, ?_⟩
    change finSnocEmbFun e x q.castSucc = e q
    simp [finSnocEmbFun]

private def finSnoc2Emb {S S' : ℕ} (e : Fin S ↪ Fin S') (x y : Fin S')
    (hx : x ∉ Set.range e) (hy : y ∉ Set.range e) (hxy : x ≠ y) :
    Fin (S + 2) ↪ Fin S' :=
  finSnocEmb (finSnocEmb e x hx) y (by
    rintro ⟨p, hp⟩
    rcases finSnocEmb_cases e x hx p with hpx | ⟨q, hpq⟩
    · exact hxy (hpx.symm.trans hp)
    · exact hy ⟨q, hpq.symm.trans hp⟩)

private lemma finSnoc2Emb_cases {S S' : ℕ} (e : Fin S ↪ Fin S') (x y : Fin S')
    (hx : x ∉ Set.range e) (hy : y ∉ Set.range e) (hxy : x ≠ y) (p : Fin (S + 2)) :
    finSnoc2Emb e x y hx hy hxy p = x ∨
      finSnoc2Emb e x y hx hy hxy p = y ∨
      ∃ q : Fin S, finSnoc2Emb e x y hx hy hxy p = e q := by
  rcases finSnocEmb_cases (finSnocEmb e x hx) y _ p with hpy | ⟨p', hp'⟩
  · exact Or.inr (Or.inl hpy)
  · rcases finSnocEmb_cases e x hx p' with hpx | ⟨q, hpq⟩
    · exact Or.inl (hp'.trans hpx)
    · exact Or.inr (Or.inr ⟨q, hp'.trans hpq⟩)

private lemma abEpsRanks_mem_Ioo_neg_one_four {M : ℕ} {N : ℝ} {a b : Fin M → ℝ} {ε : ℝ}
    (hb : ∀ i, b i = N - a i) (hN : N ∈ Set.Ioo (4 : ℝ) 6)
    (ha : ∀ i, a i ∈ Set.Ioo (2 : ℝ) 3) (hb_mem : ∀ i, b i ∈ Set.Ioo (1 : ℝ) 4)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (p : Fin (abEpsSize M)) (u : Fin 4) :
    -1 < abEpsRanks N a b ε (p, u) ∧ abEpsRanks N a b ε (p, u) < 4 := by
  have hmem : ∀ {c : ℝ}, c ∈ Set.range a ∪ Set.range b → 1 < c ∧ c < 4 := by
    rintro c (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨by linarith [(ha i).1], by linarith [(ha i).2]⟩
    · exact hb_mem i
  rcases hN with ⟨hN_lo, hN_hi⟩
  rcases abEpsRanks_eq_form hb ε p u with
    ⟨c, hc, hr⟩ | ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, hr⟩ | hr | ⟨c₁, hc₁, c₂, hc₂, hr⟩
  · obtain ⟨h1, h2⟩ := hmem hc
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h11, h12⟩ := hmem hc₁
    obtain ⟨h21, h22⟩ := hmem hc₂
    obtain ⟨h31, h32⟩ := hmem hc₃
    exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · obtain ⟨h11, h12⟩ := hmem hc₁
    obtain ⟨h21, h22⟩ := hmem hc₂
    exact ⟨by linarith, by linarith⟩

private lemma abRanks_mem_Ioo_neg_one_four {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hb : ∀ i, b i = N - a i) (hN : N ∈ Set.Ioo (4 : ℝ) 6)
    (ha : ∀ i, a i ∈ Set.Ioo (2 : ℝ) 3) (hb_mem : ∀ i, b i ∈ Set.Ioo (1 : ℝ) 4)
    (p : Fin (abSize M)) (u : Fin 4) :
    -1 < abRanks N a b (p, u) ∧ abRanks N a b (p, u) < 4 := by
  rw [← abEpsRanks_abToAbEpsEmbed N a b 0 p u]
  exact abEpsRanks_mem_Ioo_neg_one_four hb hN ha hb_mem le_rfl zero_lt_one (abToAbEpsEmbed M p) u

private def abIntervalX {M : ℕ} (a b : Fin M → ℝ) : Fin M ⊕ Fin M → ℝ
  | Sum.inl i => a i
  | Sum.inr i => b i

private lemma abInterval_disjoint {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) :
    Pairwise fun t s : Fin M ⊕ Fin M ↦
      Disjoint (Set.Icc (abIntervalX a b t) (abIntervalX a b t + 0))
        (Set.Icc (abIntervalX a b s) (abIntervalX a b s + 0)) := by
  intro t s hts
  have hne : abIntervalX a b t ≠ abIntervalX a b s := by
    rcases t with i | i <;> rcases s with j | j <;> simp only [abIntervalX]
    · exact (a_inj hli hb).ne fun h ↦ hts (congrArg Sum.inl h)
    · exact a_ne_b hli hb i j
    · exact (a_ne_b hli hb j i).symm
    · exact (b_inj hli hb).ne fun h ↦ hts (congrArg Sum.inr h)
  simp [hne]

private lemma abRanks_intra_mem_abInterval {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hb : ∀ i, b i = N - a i) (p : Fin (abSize M)) {u v : Fin 4} (huv : u ≠ v) :
    ∃ t : Fin M ⊕ Fin M,
      abRanks N a b (p, u) + abRanks N a b (p, v) ∈
        Set.Icc (abIntervalX a b t) (abIntervalX a b t + 0) := by
  rcases abRanks_pairSum_mem hb p huv with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ⟨Sum.inl i, by simp [abIntervalX, hi.symm]⟩
  · exact ⟨Sum.inr i, by simp [abIntervalX, hi.symm]⟩

private lemma abRanks_cross_notMem_abInterval {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) {p q : Fin (abSize M)} (hpq : p ≠ q) (u v : Fin 4)
    (t : Fin M ⊕ Fin M) :
    abRanks N a b (p, u) + abRanks N a b (q, v) ∉
      Set.Icc (abIntervalX a b t) (abIntervalX a b t + 0) := by
  have hmem : abIntervalX a b t ∈ Set.range a ∪ Set.range b := by
    rcases t with i | i
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  rw [← abEpsRanks_abToAbEpsEmbed N a b 0 p u, ← abEpsRanks_abToAbEpsEmbed N a b 0 q v,
    add_zero, Set.Icc_self, Set.mem_singleton_iff]
  exact abEpsRanks_cross_notMem_zero hli hb ((abToAbEpsEmbed_injective M).ne hpq) u v hmem

private noncomputable def abEpsIntervalX {M : ℕ} (N : ℝ) (a b : Fin M → ℝ) (ε : ℝ) :
    (Fin M ⊕ Fin M) ⊕ Unit → ℝ
  | Sum.inl (Sum.inl i) => a i
  | Sum.inl (Sum.inr i) => b i
  | Sum.inr () => N / 2 + ε

private def abEpsIntervalW {M : ℕ} (ε : ℝ) : (Fin M ⊕ Fin M) ⊕ Unit → ℝ
  | Sum.inl _ => ε
  | Sum.inr () => 0

private lemma abEpsIntervalW_nonneg {M : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (t : (Fin M ⊕ Fin M) ⊕ Unit) : 0 ≤ abEpsIntervalW ε t := by
  rcases t with _ | ⟨⟩ <;> simp [abEpsIntervalW, hε]

private lemma abEpsRanks_intra_mem_abEpsInterval {M : ℕ} {N : ℝ} {a b : Fin M → ℝ} {ε : ℝ}
    (hb : ∀ i, b i = N - a i) (hε : 0 ≤ ε) (p : Fin (abEpsSize M)) {u v : Fin 4}
    (huv : u ≠ v) :
    ∃ t : (Fin M ⊕ Fin M) ⊕ Unit,
      abEpsRanks N a b ε (p, u) + abEpsRanks N a b ε (p, v) ∈
        Set.Icc (abEpsIntervalX N a b ε t)
          (abEpsIntervalX N a b ε t + abEpsIntervalW ε t) := by
  rcases abEpsRanks_pairSum_mem hb ε p huv with ⟨-, hmem⟩ | ⟨-, heq⟩ | ⟨-, x, hx, heq⟩
  · rcases hmem with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨Sum.inl (Sum.inl i), by
        simp only [abEpsIntervalX, abEpsIntervalW, ← hi, Set.mem_Icc]
        exact ⟨le_rfl, by linarith⟩⟩
    · exact ⟨Sum.inl (Sum.inr i), by
        simp only [abEpsIntervalX, abEpsIntervalW, ← hi, Set.mem_Icc]
        exact ⟨le_rfl, by linarith⟩⟩
  · exact ⟨Sum.inr (), by simp [abEpsIntervalX, abEpsIntervalW, heq]⟩
  · rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | hx0
    · exact ⟨Sum.inl (Sum.inl i), by
        simp only [abEpsIntervalX, abEpsIntervalW, ← heq, Set.mem_Icc]
        exact ⟨by linarith, le_rfl⟩⟩
    · exact ⟨Sum.inl (Sum.inr i), by
        simp only [abEpsIntervalX, abEpsIntervalW, ← heq, Set.mem_Icc]
        exact ⟨by linarith, le_rfl⟩⟩
    · rw [Set.mem_singleton_iff] at hx0
      subst hx0
      exact ⟨Sum.inr (), by simp [abEpsIntervalX, abEpsIntervalW, ← heq]⟩

private lemma exists_abEpsInterval_separated {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (Pairwise fun t s : (Fin M ⊕ Fin M) ⊕ Unit ↦
        Disjoint
          (Set.Icc (abEpsIntervalX N a b ε t) (abEpsIntervalX N a b ε t + abEpsIntervalW ε t))
          (Set.Icc (abEpsIntervalX N a b ε s) (abEpsIntervalX N a b ε s + abEpsIntervalW ε s))) ∧
      (∀ {p q : Fin (abEpsSize M)}, p ≠ q → ∀ (u v : Fin 4) (t : (Fin M ⊕ Fin M) ⊕ Unit),
        abEpsRanks N a b ε (p, u) + abEpsRanks N a b ε (q, v) ∉
          Set.Icc (abEpsIntervalX N a b ε t)
            (abEpsIntervalX N a b ε t + abEpsIntervalW ε t)) := by
  obtain ⟨ε, hε0, hε1, haa, hbb, hab, hhalf, hcross⟩ := exists_abEpsRanks_separated hli hb
  refine ⟨ε, hε0, hε1, ?_, ?_⟩
  · intro t s hts
    rcases t with (i | i) | ⟨⟩ <;> rcases s with (j | j) | ⟨⟩ <;>
      simp only [abEpsIntervalX, abEpsIntervalW, add_zero, Set.Icc_self]
    · exact haa fun h ↦ hts (congrArg (Sum.inl ∘ Sum.inl) h)
    · exact hab i j
    · exact Set.disjoint_singleton_right.mpr (hhalf i).1
    · exact (hab j i).symm
    · exact hbb fun h ↦ hts (congrArg (Sum.inl ∘ Sum.inr) h)
    · exact Set.disjoint_singleton_right.mpr (hhalf i).2
    · exact Set.disjoint_singleton_left.mpr (hhalf j).1
    · exact Set.disjoint_singleton_left.mpr (hhalf j).2
    · exact absurd rfl hts
  · intro p q hpq u v t
    rcases t with (i | i) | ⟨⟩ <;>
      simp only [abEpsIntervalX, abEpsIntervalW, add_zero, Set.Icc_self, Set.mem_singleton_iff]
    · exact (hcross hpq u v i).1
    · exact (hcross hpq u v i).2.1
    · rcases M with _ | M'
      · exfalso
        have h0 : abEpsSize 0 = 1 := by rw [abEpsSize_def]; decide
        have hp : p.1 < abEpsSize 0 := p.isLt
        have hq : q.1 < abEpsSize 0 := q.isLt
        exact hpq (Fin.ext (by omega))
      · exact (hcross hpq u v 0).2.2

private def oddAbIdxEmbFun (K : ℕ) : (Fin K ⊕ Fin K) ⊕ Unit → Fin (K + 1) ⊕ Fin (K + 1)
  | Sum.inl (Sum.inl i) => Sum.inl i.castSucc
  | Sum.inl (Sum.inr i) => Sum.inr i.castSucc
  | Sum.inr () => Sum.inl (Fin.last K)

private def oddAbIdxEmb (K : ℕ) : (Fin K ⊕ Fin K) ⊕ Unit ↪ Fin (K + 1) ⊕ Fin (K + 1) where
  toFun := oddAbIdxEmbFun K
  inj' x y h := by
    rcases x with (i | i) | ⟨⟩ <;> rcases y with (j | j) | ⟨⟩ <;>
      simp only [oddAbIdxEmbFun, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · exact congrArg (Sum.inl ∘ Sum.inl) (Fin.castSucc_injective K h)
    · exact absurd h (Fin.castSucc_ne_last i)
    · exact congrArg (Sum.inl ∘ Sum.inr) (Fin.castSucc_injective K h)
    · exact absurd h.symm (Fin.castSucc_ne_last j)
    · rfl

private lemma oddAbIdxEmb_apply (K : ℕ) (t : (Fin K ⊕ Fin K) ⊕ Unit) :
    oddAbIdxEmb K t = oddAbIdxEmbFun K t := rfl

private def oddAbEpsIdxEmbFun (K : ℕ) :
    ((Fin K ⊕ Fin K) ⊕ Unit) ⊕ Unit → (Fin (K + 1) ⊕ Fin (K + 1)) ⊕ Unit
  | Sum.inl (Sum.inl (Sum.inl i)) => Sum.inl (Sum.inl i.castSucc)
  | Sum.inl (Sum.inl (Sum.inr i)) => Sum.inl (Sum.inr i.castSucc)
  | Sum.inl (Sum.inr ()) => Sum.inr ()
  | Sum.inr () => Sum.inl (Sum.inl (Fin.last K))

private def oddAbEpsIdxEmb (K : ℕ) :
    ((Fin K ⊕ Fin K) ⊕ Unit) ⊕ Unit ↪ (Fin (K + 1) ⊕ Fin (K + 1)) ⊕ Unit where
  toFun := oddAbEpsIdxEmbFun K
  inj' x y h := by
    rcases x with ((i | i) | ⟨⟩) | ⟨⟩ <;> rcases y with ((j | j) | ⟨⟩) | ⟨⟩ <;>
      simp only [oddAbEpsIdxEmbFun, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · exact congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Fin.castSucc_injective K h)
    · exact absurd h (Fin.castSucc_ne_last i)
    · exact congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Fin.castSucc_injective K h)
    · rfl
    · exact absurd h.symm (Fin.castSucc_ne_last j)
    · rfl

private lemma oddAbEpsIdxEmb_apply (K : ℕ) (t : ((Fin K ⊕ Fin K) ⊕ Unit) ⊕ Unit) :
    oddAbEpsIdxEmb K t = oddAbEpsIdxEmbFun K t := rfl

end Helpers

section ComplEvenConstructions

/-- `(abSize M) K_4` is a `(2 * (2 * M))`-threshold graph via the `(A, B)`-assignment. -/
theorem isKThresholdGraph_compl_four_even_abSize (M : ℕ) :
    ((completeEquipartiteGraph (abSize M) 4)ᶜ).IsKThresholdGraph (2 * (2 * M)) := by
  obtain ⟨v, hv_li, _⟩ := exists_linIndep_mem_Ioo_two_three (M + 1)
  let N : ℝ := v 0
  let a : Fin M → ℝ := fun i ↦ v i.succ
  let b : Fin M → ℝ := fun i ↦ N - a i
  have hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ) := by
    convert hv_li; ext t; cases t using Fin.cases <;> rfl
  refine isKThresholdGraph_even_of_disjoint_Icc (ι := Fin M ⊕ Fin M)
    (by simp; omega) (r := abRanks N a b) (x := abIntervalX a b) (w := fun _ ↦ 0)
    (fun _ ↦ le_rfl) (abInterval_disjoint hli fun _ ↦ rfl) (fun u v hadj ↦ ?_)
    fun u v huv hna t ↦ ?_
  · simp only [compl_adj, ne_eq, completeEquipartiteGraph_adj, not_not] at hadj
    rcases u with ⟨p, u₁⟩; rcases v with ⟨q, v₁⟩
    rcases hadj with ⟨huv, hpq⟩
    dsimp only at hpq; subst hpq
    exact abRanks_intra_mem_abInterval (fun _ ↦ rfl) p fun h ↦ huv (Prod.ext rfl h)
  · simp only [compl_adj, ne_eq, completeEquipartiteGraph_adj, not_and, not_not] at hna
    exact abRanks_cross_notMem_abInterval hli (fun _ ↦ rfl) (hna huv) u.2 v.2 t

/-- `(abEpsSize M) K_4` is a `(2 * (2 * M + 1))`-threshold graph via the `(A, B, ε)`-assignment. -/
theorem isKThresholdGraph_compl_four_even_abEpsSize (M : ℕ) :
    ((completeEquipartiteGraph (abEpsSize M) 4)ᶜ).IsKThresholdGraph (2 * (2 * M + 1)) := by
  obtain ⟨v, hv_li, _⟩ := exists_linIndep_mem_Ioo_two_three (M + 1)
  let N : ℝ := v 0
  let a : Fin M → ℝ := fun i ↦ v i.succ
  let b : Fin M → ℝ := fun i ↦ N - a i
  have hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ) := by
    convert hv_li; ext t; cases t using Fin.cases <;> rfl
  obtain ⟨ε, hε0, _, hdisj, hcross⟩ := exists_abEpsInterval_separated hli fun _ ↦ rfl
  refine isKThresholdGraph_even_of_disjoint_Icc (ι := (Fin M ⊕ Fin M) ⊕ Unit)
    (by simp; omega) (r := abEpsRanks N a b ε)
    (x := abEpsIntervalX N a b ε) (w := abEpsIntervalW ε)
    (abEpsIntervalW_nonneg hε0.le) hdisj (fun u v hadj ↦ ?_) fun u v huv hna t ↦ ?_
  · simp only [compl_adj, ne_eq, completeEquipartiteGraph_adj, not_not] at hadj
    rcases u with ⟨p, u₁⟩; rcases v with ⟨q, v₁⟩
    rcases hadj with ⟨huv, hpq⟩
    dsimp only at hpq; subst hpq
    exact abEpsRanks_intra_mem_abEpsInterval (fun _ ↦ rfl) hε0.le p fun h ↦ huv (Prod.ext rfl h)
  · simp only [compl_adj, ne_eq, completeEquipartiteGraph_adj, not_and, not_not] at hna
    exact hcross (hna huv) u.2 v.2 t

/-- Whenever `n ≤ k4Bound m`, `nK_4` is a `(2 * m)`-threshold graph. -/
theorem isKThresholdGraph_compl_four_even_of_le {n m : ℕ} (hn : n ≤ k4Bound m) :
    ((completeEquipartiteGraph n 4)ᶜ).IsKThresholdGraph (2 * m) := by
  rcases Nat.even_or_odd' m with ⟨M, rfl | rfl⟩
  · rw [k4Bound_even, ← abSize_def] at hn
    exact (complEquipartiteEmb ⟨Fin.castLE hn, Fin.castLE_injective hn⟩).isKThresholdGraph
      (isKThresholdGraph_compl_four_even_abSize M)
  · rw [k4Bound_odd, ← abEpsSize_def] at hn
    exact (complEquipartiteEmb ⟨Fin.castLE hn, Fin.castLE_injective hn⟩).isKThresholdGraph
      (isKThresholdGraph_compl_four_even_abEpsSize M)

end ComplEvenConstructions

section ComplOddConstructions

/-- `(abSize K + 1) K_4` is a `(2 * (2 * K + 1) - 1)`-threshold graph by adjoining the extreme
Type I block `K_4(a_last)` to the `(A, B)`-assignment. -/
theorem isKThresholdGraph_compl_four_odd_abSize (K : ℕ) :
    ((completeEquipartiteGraph (abSize K + 1) 4)ᶜ).IsKThresholdGraph (2 * (2 * K + 1) - 1) := by
  obtain ⟨N, a, b, vLast, hli, hb, hN, hab_cast, hvLast, haLast⟩ :=
    exists_scaled_ab_params K 10 (by norm_num)
  have haLast_gt : 20 < a (Fin.last K) := by
    rw [haLast]; norm_num at hvLast ⊢; linarith [hvLast.1]
  let blkEmb := finSnocEmb (abLift K) (abLastIa K) (abLastIa_notMem_range_abLift K)
  have hblk : ∀ p, blkEmb p = abLastIa K ∨ ∃ q, blkEmb p = abLift K q :=
    finSnocEmb_cases (abLift K) (abLastIa K) (abLastIa_notMem_range_abLift K)
  let r : Fin (abSize K + 1) × Fin 4 → ℝ := fun u ↦ abRanks N a b (blkEmb u.1, u.2)
  have hr_hi : ∀ w : Fin (abSize K + 1) × Fin 4, r w ≤ a (Fin.last K) / 2 := by
    rintro ⟨p, u⟩
    rcases hblk p with hp | ⟨q, hp⟩
    · simp only [r, hp, abRanks_abLastIa, le_rfl]
    · simp only [r, hp, abRanks_abLift]
      have hlt := (abRanks_mem_Ioo_neg_one_four (a := a ∘ Fin.castSucc) (b := b ∘ Fin.castSucc)
        (fun i ↦ hb i.castSucc) hN (fun i ↦ (hab_cast i).1) (fun i ↦ (hab_cast i).2) q u).2
      linarith
  refine isKThresholdGraph_odd_of_disjoint_Icc (ι := (Fin K ⊕ Fin K) ⊕ Unit)
    (by omega) (by simp; omega) (r := r)
    (x := abIntervalX a b ∘ oddAbIdxEmb K) (w := fun _ ↦ 0) (Sum.inr ())
    (fun _ ↦ le_rfl)
    (fun t s hts ↦ abInterval_disjoint hli hb ((oddAbIdxEmb K).injective.ne hts))
    (fun t ht ↦ ?_) (fun u v hadj ↦ ?_) (fun u v huv hna t ↦ ?_) fun u v _ ↦ ?_
  · rcases t with (i | i) | ⟨⟩
    · change a i.castSucc < a (Fin.last K); linarith [(hab_cast i).1.2]
    · change b i.castSucc < a (Fin.last K); linarith [(hab_cast i).2.2]
    · exact absurd rfl ht
  · simp only [compl_adj, ne_eq, completeEquipartiteGraph_adj, not_not] at hadj
    rcases u with ⟨p, u₁⟩; rcases v with ⟨q, v₁⟩
    rcases hadj with ⟨huv, hpq⟩
    dsimp only at hpq; subst hpq
    have huv' : u₁ ≠ v₁ := fun h ↦ huv (Prod.ext rfl h)
    rcases hblk p with hp | ⟨q, hp⟩
    · refine ⟨Sum.inr (), ?_⟩
      simp only [r, hp, abRanks_abLastIa, Function.comp_apply, oddAbIdxEmb_apply, oddAbIdxEmbFun,
        abIntervalX, add_zero, Set.Icc_self, Set.mem_singleton_iff]
      ring
    · obtain ⟨t₀, ht₀⟩ := abRanks_intra_mem_abInterval
        (a := a ∘ Fin.castSucc) (b := b ∘ Fin.castSucc) (fun i : Fin K ↦ hb i.castSucc) q huv'
      refine ⟨Sum.inl t₀, ?_⟩
      simp only [r, hp, abRanks_abLift]
      rcases t₀ with i | i <;> simpa [oddAbIdxEmb_apply, oddAbIdxEmbFun, abIntervalX] using ht₀
  · simp only [compl_adj, ne_eq, completeEquipartiteGraph_adj, not_and, not_not] at hna
    exact abRanks_cross_notMem_abInterval hli hb (blkEmb.injective.ne (hna huv)) u.2 v.2
      (oddAbIdxEmb K t)
  · change r u + r v ≤ a (Fin.last K) + 0
    linarith [hr_hi u, hr_hi v]

/-- `(abEpsSize K + 1) K_4` is a `(2 * (2 * K + 2) - 1)`-threshold graph by adjoining the extreme
Type I block `K_4(a_last)` to the `(A, B, ε)`-assignment. -/
theorem isKThresholdGraph_compl_four_odd_abEpsSize (K : ℕ) :
    ((completeEquipartiteGraph (abEpsSize K + 1) 4)ᶜ).IsKThresholdGraph (2 * (2 * K + 2) - 1) := by
  obtain ⟨N, a, b, vLast, hli, hb, hN, hab_cast, hvLast, haLast⟩ :=
    exists_scaled_ab_params K 10 (by norm_num)
  have haLast_gt : 20 < a (Fin.last K) := by
    rw [haLast]; norm_num at hvLast ⊢; linarith [hvLast.1]
  obtain ⟨ε, hε0, hε1, hdisj, hcross⟩ := exists_abEpsInterval_separated hli hb
  let blkEmb := finSnocEmb (abEpsLift K) (abEpsLastIa K) (abEpsLastIa_notMem_range_abEpsLift K)
  have hblk : ∀ p, blkEmb p = abEpsLastIa K ∨ ∃ q, blkEmb p = abEpsLift K q :=
    finSnocEmb_cases (abEpsLift K) (abEpsLastIa K) (abEpsLastIa_notMem_range_abEpsLift K)
  let r : Fin (abEpsSize K + 1) × Fin 4 → ℝ := fun u ↦ abEpsRanks N a b ε (blkEmb u.1, u.2)
  have hr_hi : ∀ w : Fin (abEpsSize K + 1) × Fin 4, r w ≤ (a (Fin.last K) + ε) / 2 := by
    rintro ⟨p, u⟩
    rcases hblk p with hp | ⟨q, hp⟩
    · simp only [r, hp, abEpsRanks_abEpsLastIa]
      linarith
    · simp only [r, hp, abEpsRanks_abEpsLift]
      have hlt := (abEpsRanks_mem_Ioo_neg_one_four (a := a ∘ Fin.castSucc) (b := b ∘ Fin.castSucc)
        (fun i ↦ hb i.castSucc) hN (fun i ↦ (hab_cast i).1) (fun i ↦ (hab_cast i).2) hε0.le hε1 q
        u).2
      linarith
  refine isKThresholdGraph_odd_of_disjoint_Icc (ι := ((Fin K ⊕ Fin K) ⊕ Unit) ⊕ Unit)
    (by omega) (by simp; omega) (r := r)
    (x := abEpsIntervalX N a b ε ∘ oddAbEpsIdxEmb K)
    (w := abEpsIntervalW ε ∘ oddAbEpsIdxEmb K) (Sum.inr ())
    (fun t ↦ abEpsIntervalW_nonneg hε0.le (oddAbEpsIdxEmb K t))
    (fun t s hts ↦ hdisj ((oddAbEpsIdxEmb K).injective.ne hts))
    (fun t ht ↦ ?_) (fun u v hadj ↦ ?_) (fun u v huv hna t ↦ ?_) fun u v _ ↦ ?_
  · rcases t with ((i | i) | ⟨⟩) | ⟨⟩
    · change a i.castSucc < a (Fin.last K); linarith [(hab_cast i).1.2]
    · change b i.castSucc < a (Fin.last K); linarith [(hab_cast i).2.2]
    · change N / 2 + ε < a (Fin.last K); linarith [hN.2]
    · exact absurd rfl ht
  · simp only [compl_adj, ne_eq, completeEquipartiteGraph_adj, not_not] at hadj
    rcases u with ⟨p, u₁⟩; rcases v with ⟨q, v₁⟩
    rcases hadj with ⟨huv, hpq⟩
    dsimp only at hpq; subst hpq
    have huv' : u₁ ≠ v₁ := fun h ↦ huv (Prod.ext rfl h)
    rcases hblk p with hp | ⟨q, hp⟩
    · refine ⟨Sum.inr (), ?_⟩
      simp only [r, hp, abEpsRanks_abEpsLastIa, Function.comp_apply, oddAbEpsIdxEmb_apply,
        oddAbEpsIdxEmbFun, abEpsIntervalX, abEpsIntervalW, Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨t₀, ht₀⟩ := abEpsRanks_intra_mem_abEpsInterval
        (a := a ∘ Fin.castSucc) (b := b ∘ Fin.castSucc) (fun i : Fin K ↦ hb i.castSucc) hε0.le q
        huv'
      refine ⟨Sum.inl t₀, ?_⟩
      simp only [r, hp, abEpsRanks_abEpsLift]
      rcases t₀ with (i | i) | ⟨⟩ <;>
        simpa [oddAbEpsIdxEmb_apply, oddAbEpsIdxEmbFun, abEpsIntervalX, abEpsIntervalW] using ht₀
  · simp only [compl_adj, ne_eq, completeEquipartiteGraph_adj, not_and, not_not] at hna
    exact hcross (blkEmb.injective.ne (hna huv)) u.2 v.2 (oddAbEpsIdxEmb K t)
  · change r u + r v ≤ a (Fin.last K) + ε
    linarith [hr_hi u, hr_hi v]

/-- For every `1 ≤ m`, `(k4Bound (m - 1) + 1) K_4` is a `(2 * m - 1)`-threshold graph. -/
theorem isKThresholdGraph_compl_four_odd {m : ℕ} (hm : 1 ≤ m) :
    ((completeEquipartiteGraph (k4Bound (m - 1) + 1) 4)ᶜ).IsKThresholdGraph (2 * m - 1) := by
  rcases Nat.even_or_odd' (m - 1) with ⟨K, hK | hK⟩
  · have hm_eq : m = 2 * K + 1 := by omega
    rw [hK, k4Bound_even, ← abSize_def, hm_eq]
    exact isKThresholdGraph_compl_four_odd_abSize K
  · have hm_eq : m = 2 * K + 2 := by omega
    rw [hK, k4Bound_odd, ← abEpsSize_def, hm_eq]
    exact isKThresholdGraph_compl_four_odd_abEpsSize K

end ComplOddConstructions

section CompleteEquipartiteEvenConstructions

/-- `K_{(abSize K + 2)×4}` is a `(2 * (2 * K + 1))`-threshold graph by adjoining both extreme
Type I blocks `E_4(a_last)` and `E_4(b_last)` to the `(A, B)`-assignment. -/
theorem isKThresholdGraph_completeEquipartite_four_even_abSize (K : ℕ) :
    (completeEquipartiteGraph (abSize K + 2) 4).IsKThresholdGraph (2 * (2 * K + 1)) := by
  obtain ⟨N, a, b, vLast, hli, hb, hN, hab_cast, hvLast, haLast⟩ :=
    exists_scaled_ab_params K (-10) (by norm_num)
  have haLast_lt : a (Fin.last K) < -20 := by
    rw [haLast]; norm_num at hvLast ⊢; linarith [hvLast.1]
  have hbLast_gt : 24 < b (Fin.last K) := by
    have := hb (Fin.last K); linarith [hN.1]
  let blkEmb := finSnoc2Emb (abLift K) (abLastIa K) (abLastIb K)
    (abLastIa_notMem_range_abLift K) (abLastIb_notMem_range_abLift K) (abLastIa_ne_abLastIb K)
  have hblk : ∀ p, blkEmb p = abLastIa K ∨ blkEmb p = abLastIb K ∨ ∃ q, blkEmb p = abLift K q :=
    finSnoc2Emb_cases (abLift K) (abLastIa K) (abLastIb K)
      (abLastIa_notMem_range_abLift K) (abLastIb_notMem_range_abLift K) (abLastIa_ne_abLastIb K)
  let r : Fin (abSize K + 2) × Fin 4 → ℝ := fun u ↦ abRanks N a b (blkEmb u.1, u.2)
  have hr_bounds : ∀ w : Fin (abSize K + 2) × Fin 4,
      a (Fin.last K) / 2 ≤ r w ∧ r w ≤ b (Fin.last K) / 2 := by
    rintro ⟨p, u⟩
    rcases hblk p with hp | hp | ⟨q, hp⟩
    · simp only [r, hp, abRanks_abLastIa]
      exact ⟨le_rfl, by linarith⟩
    · simp only [r, hp, abRanks_abLastIb]
      exact ⟨by linarith, le_rfl⟩
    · simp only [r, hp, abRanks_abLift]
      obtain ⟨hlo, hhi⟩ := abRanks_mem_Ioo_neg_one_four (a := a ∘ Fin.castSucc)
        (b := b ∘ Fin.castSucc) (fun i ↦ hb i.castSucc) hN (fun i ↦ (hab_cast i).1)
        (fun i ↦ (hab_cast i).2) q u
      exact ⟨by linarith, by linarith⟩
  refine isKThresholdGraph_compl_even_of_disjoint_Icc (ι := Fin (K + 1) ⊕ Fin (K + 1))
    (by omega) (by simp; omega) (r := r)
    (x := abIntervalX a b) (w := fun _ ↦ 0)
    (Sum.inl (Fin.last K)) (Sum.inr (Fin.last K))
    (fun _ ↦ le_rfl) (abInterval_disjoint hli hb)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun u v huv hna ↦ ?_) (fun u v hadj t ↦ ?_)
    (fun u v _ ↦ ?_) fun u v _ ↦ ?_
  · rcases t with i | i
    · cases i using Fin.lastCases with
      | last => exact absurd rfl ht
      | cast j => change a (Fin.last K) < a j.castSucc; linarith [(hab_cast j).1.1]
    · cases i using Fin.lastCases with
      | last => change a (Fin.last K) < b (Fin.last K); linarith
      | cast j => change a (Fin.last K) < b j.castSucc; linarith [(hab_cast j).2.1]
  · rcases t with i | i
    · cases i using Fin.lastCases with
      | last => change a (Fin.last K) < b (Fin.last K); linarith
      | cast j => change a j.castSucc < b (Fin.last K); linarith [(hab_cast j).1.2]
    · cases i using Fin.lastCases with
      | last => exact absurd rfl ht
      | cast j => change b j.castSucc < b (Fin.last K); linarith [(hab_cast j).2.2]
  · rw [completeEquipartiteGraph_adj, not_not] at hna
    rcases u with ⟨p, u₁⟩; rcases v with ⟨q, v₁⟩
    dsimp only at hna; subst hna
    exact abRanks_intra_mem_abInterval hb (blkEmb p) fun h ↦ huv (Prod.ext rfl h)
  · rw [completeEquipartiteGraph_adj] at hadj
    exact abRanks_cross_notMem_abInterval hli hb (blkEmb.injective.ne hadj) u.2 v.2 t
  · change a (Fin.last K) ≤ r u + r v
    linarith [(hr_bounds u).1, (hr_bounds v).1]
  · change r u + r v ≤ b (Fin.last K) + 0
    linarith [(hr_bounds u).2, (hr_bounds v).2]

/-- `K_{(abEpsSize K + 2)×4}` is a `(2 * (2 * K + 2))`-threshold graph by adjoining both extreme
Type I blocks `E_4(a_last)` and `E_4(b_last)` to the `(A, B, ε)`-assignment. -/
theorem isKThresholdGraph_completeEquipartite_four_even_abEpsSize (K : ℕ) :
    (completeEquipartiteGraph (abEpsSize K + 2) 4).IsKThresholdGraph (2 * (2 * K + 2)) := by
  obtain ⟨N, a, b, vLast, hli, hb, hN, hab_cast, hvLast, haLast⟩ :=
    exists_scaled_ab_params K (-10) (by norm_num)
  have haLast_lt : a (Fin.last K) < -20 := by
    rw [haLast]; norm_num at hvLast ⊢; linarith [hvLast.1]
  have hbLast_gt : 24 < b (Fin.last K) := by
    have := hb (Fin.last K); linarith [hN.1]
  obtain ⟨ε, hε0, hε1, hdisj, hcross⟩ := exists_abEpsInterval_separated hli hb
  let blkEmb := finSnoc2Emb (abEpsLift K) (abEpsLastIa K) (abEpsLastIb K)
    (abEpsLastIa_notMem_range_abEpsLift K) (abEpsLastIb_notMem_range_abEpsLift K)
    (abEpsLastIa_ne_abEpsLastIb K)
  have hblk : ∀ p, blkEmb p = abEpsLastIa K ∨ blkEmb p = abEpsLastIb K ∨
      ∃ q, blkEmb p = abEpsLift K q :=
    finSnoc2Emb_cases (abEpsLift K) (abEpsLastIa K) (abEpsLastIb K)
      (abEpsLastIa_notMem_range_abEpsLift K) (abEpsLastIb_notMem_range_abEpsLift K)
      (abEpsLastIa_ne_abEpsLastIb K)
  let r : Fin (abEpsSize K + 2) × Fin 4 → ℝ := fun u ↦ abEpsRanks N a b ε (blkEmb u.1, u.2)
  have hr_bounds : ∀ w : Fin (abEpsSize K + 2) × Fin 4,
      a (Fin.last K) / 2 ≤ r w ∧ r w ≤ (b (Fin.last K) + ε) / 2 := by
    rintro ⟨p, u⟩
    rcases hblk p with hp | hp | ⟨q, hp⟩
    · simp only [r, hp, abEpsRanks_abEpsLastIa]
      exact ⟨le_rfl, by linarith⟩
    · simp only [r, hp, abEpsRanks_abEpsLastIb]
      exact ⟨by linarith, by linarith⟩
    · simp only [r, hp, abEpsRanks_abEpsLift]
      obtain ⟨hlo, hhi⟩ := abEpsRanks_mem_Ioo_neg_one_four (a := a ∘ Fin.castSucc)
        (b := b ∘ Fin.castSucc) (fun i ↦ hb i.castSucc) hN (fun i ↦ (hab_cast i).1)
        (fun i ↦ (hab_cast i).2) hε0.le hε1 q u
      exact ⟨by linarith, by linarith⟩
  refine isKThresholdGraph_compl_even_of_disjoint_Icc
    (ι := (Fin (K + 1) ⊕ Fin (K + 1)) ⊕ Unit)
    (by omega) (by simp; omega) (r := r)
    (x := abEpsIntervalX N a b ε) (w := abEpsIntervalW ε)
    (Sum.inl (Sum.inl (Fin.last K))) (Sum.inl (Sum.inr (Fin.last K)))
    (abEpsIntervalW_nonneg hε0.le) hdisj
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun u v huv hna ↦ ?_) (fun u v hadj t ↦ ?_)
    (fun u v _ ↦ ?_) fun u v _ ↦ ?_
  · rcases t with (i | i) | ⟨⟩
    · cases i using Fin.lastCases with
      | last => exact absurd rfl ht
      | cast j => change a (Fin.last K) < a j.castSucc; linarith [(hab_cast j).1.1]
    · cases i using Fin.lastCases with
      | last => change a (Fin.last K) < b (Fin.last K); linarith
      | cast j => change a (Fin.last K) < b j.castSucc; linarith [(hab_cast j).2.1]
    · change a (Fin.last K) < N / 2 + ε; linarith [hN.1]
  · rcases t with (i | i) | ⟨⟩
    · cases i using Fin.lastCases with
      | last => change a (Fin.last K) < b (Fin.last K); linarith
      | cast j => change a j.castSucc < b (Fin.last K); linarith [(hab_cast j).1.2]
    · cases i using Fin.lastCases with
      | last => exact absurd rfl ht
      | cast j => change b j.castSucc < b (Fin.last K); linarith [(hab_cast j).2.2]
    · change N / 2 + ε < b (Fin.last K); linarith [hN.2]
  · rw [completeEquipartiteGraph_adj, not_not] at hna
    rcases u with ⟨p, u₁⟩; rcases v with ⟨q, v₁⟩
    dsimp only at hna; subst hna
    exact abEpsRanks_intra_mem_abEpsInterval hb hε0.le (blkEmb p) fun h ↦ huv (Prod.ext rfl h)
  · rw [completeEquipartiteGraph_adj] at hadj
    exact hcross (blkEmb.injective.ne hadj) u.2 v.2 t
  · change a (Fin.last K) ≤ r u + r v
    linarith [(hr_bounds u).1, (hr_bounds v).1]
  · change r u + r v ≤ b (Fin.last K) + ε
    linarith [(hr_bounds u).2, (hr_bounds v).2]

/-- For every `1 ≤ m`, `K_{(k4Bound (m - 1) + 2)×4}` is a `(2 * m)`-threshold graph. -/
theorem isKThresholdGraph_completeEquipartite_four_even {m : ℕ} (hm : 1 ≤ m) :
    (completeEquipartiteGraph (k4Bound (m - 1) + 2) 4).IsKThresholdGraph (2 * m) := by
  rcases Nat.even_or_odd' (m - 1) with ⟨K, hK | hK⟩
  · have hm_eq : m = 2 * K + 1 := by omega
    rw [hK, k4Bound_even, ← abSize_def, hm_eq]
    exact isKThresholdGraph_completeEquipartite_four_even_abSize K
  · have hm_eq : m = 2 * K + 2 := by omega
    rw [hK, k4Bound_odd, ← abEpsSize_def, hm_eq]
    exact isKThresholdGraph_completeEquipartite_four_even_abEpsSize K

end CompleteEquipartiteEvenConstructions

end Papers.arxiv_2212_00745
