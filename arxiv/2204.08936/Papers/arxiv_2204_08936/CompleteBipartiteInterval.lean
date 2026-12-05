module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "On
   Permutations Avoiding Partially Ordered Patterns Defined by Bipartite Graphs",
   arXiv:2204.08936, https://arxiv.org/abs/2204.08936, DOI: https://doi.org/10.37236/11199.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08936.BipartiteIntro
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Interval and Singleton Complete Bipartite Partially Ordered Patterns

Inclusion–exclusion recurrences and ordinary generating functions for complete bipartite partially
ordered patterns `(A / B)` whose upper part `A` is a contiguous interval `[i, i + j]`
(including triples, adjacent pairs, and singletons) from Sections 1 and 2 of Sergey Kitaev and
Artem Pyatkin, *On permutations avoiding
partially ordered patterns defined by bipartite graphs* (`arXiv:2204.08936`,
`main.tex`, lines 149–256), formalized under standard Lean axioms.

## Main declarations

- `card_filter_Icc_fin`, `contains_completeBipartite_deletePos_of_ne`,
  `contains_completeBipartite_eraseValues_of_notMem`, `descFactorial_one_int`,
  `descFactorial_two_int`, `coeff_sum_range_C_mul_X_pow`: shared counting, complete bipartite
  deletion/erasure, descending-factorial, and finite polynomial power-series utilities.
- `avoidCount_completeBipartite_interval`, `avoidCount_completeBipartite_triple`,
  `avoidCount_completeBipartite_pair_adj`, `avoidCount_completeBipartite_singleton_succ`: interval
  inclusion–exclusion recurrence (`A = [i, i + j]`) and specializations to triples (`j = 2`),
  adjacent pairs (`j = 1`), and singleton upper parts (`j = 0`).
- `avoidCount_completeBipartite_singleton`, `mul_avoidOgf_completeBipartite_singleton`,
  `avoidOgf_completeBipartite_singleton`: closed-form avoidance count and ordinary generating
  function for singleton-part complete bipartite POPs (`k ≥ 1`).

## Source correspondence (`main.tex`, `arXiv:2204.08936`)

- Theorem 1.1 (, lines 149–156): `avoidCount_completeBipartite_singleton`,
  `mul_avoidOgf_completeBipartite_singleton`, `avoidOgf_completeBipartite_singleton`.
- Theorem 2.1 (, lines 221–232): `avoidCount_completeBipartite_pair_adj`.
- Theorem 2.2 (, lines 237–256): `avoidCount_completeBipartite_interval`,
  `avoidCount_completeBipartite_triple`, `avoidCount_completeBipartite_singleton_succ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section IntervalCompleteBipartiteAndSingleton

/-- Cardinality of the discrete interval `{x : Fin N | a ≤ x.val ∧ x.val ≤ b}` when
`a ≤ b < N`. -/
theorem card_filter_Icc_fin {N a b : ℕ} (hab : a ≤ b) (hb : b < N) :
    (Finset.univ.filter fun x : Fin N ↦ a ≤ x.val ∧ x.val ≤ b).card = b - a + 1 := by
  have hbij : (Finset.univ : Finset (Fin (b - a + 1))).card =
      (Finset.univ.filter fun x : Fin N ↦ a ≤ x.val ∧ x.val ≤ b).card := by
    refine Finset.card_bij (fun (m : Fin (b - a + 1)) _ ↦ (⟨a + m.val, by omega⟩ : Fin N))
      (fun m _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun m₁ _ m₂ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun x hx ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨⟨x.val - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

/-- If an occurrence `e` of `completeBipartite k hk A` in `ω` avoids position `pos`, then
`ω.deletePos pos` still contains `completeBipartite k hk A`. -/
theorem contains_completeBipartite_deletePos_of_ne {k n : ℕ} (hk : 0 < k)
    (A : Finset (Fin k)) {ω : Equiv.Perm (Fin (n + 1))} {pos : Fin (n + 1)}
    {e : Fin k ↪o Fin (n + 1)} (he : ∀ a ∈ A, ∀ b : Fin k, b ∉ A → ω (e b) < ω (e a))
    (hpos : ∀ x : Fin k, e x ≠ pos) :
    (ω.deletePos pos).ContainsPosetPattern (completeBipartite k hk A) := by
  let p := completeBipartite k hk A
  let e' : Fin p.size ↪o Fin (n + 1) :=
    (Fin.castOrderIso (size_completeBipartite k hk A)).toOrderEmbedding.trans e
  have he' : p.IsEmbedding ω e' := (isEmbedding_def _ _ _).mpr fun a b hab ↦
    let h := (lt_completeBipartite_iff k hk A a b).mp hab; he _ h.2 _ h.1
  exact containsPosetPattern_deletePos_of_forall_ne he' fun x ↦
    hpos (x.cast (size_completeBipartite k hk A))

/-- If an occurrence `e` of `completeBipartite k hk A` in `ω` uses no value from `V`, then
`ω.eraseValues V` still contains `completeBipartite k hk A`. -/
theorem contains_completeBipartite_eraseValues_of_notMem {k n : ℕ} (hk : 0 < k)
    (A : Finset (Fin k)) {ω : Equiv.Perm (Fin n)} {V : Finset (Fin n)}
    {e : Fin k ↪o Fin n} (he : ∀ a ∈ A, ∀ b : Fin k, b ∉ A → ω (e b) < ω (e a))
    (hV : ∀ x : Fin k, ω (e x) ∉ V) :
    (ω.eraseValues V).ContainsPosetPattern (completeBipartite k hk A) := by
  let p := completeBipartite k hk A
  let e' : Fin p.size ↪o Fin n :=
    (Fin.castOrderIso (size_completeBipartite k hk A)).toOrderEmbedding.trans e
  have he' : p.IsEmbedding ω e' := (isEmbedding_def _ _ _).mpr fun a b hab ↦
    let h := (lt_completeBipartite_iff k hk A a b).mp hab; he _ h.2 _ h.1
  exact containsPosetPattern_eraseValues_of_forall_notMem he' fun x ↦
    hV (x.cast (size_completeBipartite k hk A))

/-- Inclusion–exclusion recurrence for complete bipartite POPs `p = (A / B)` of length `k` whose
upper part `A` is a contiguous interval `[i, i + j]` inside `Fin k` (`i + j < k`, `j + 2 ≤ k`). -/
theorem avoidCount_completeBipartite_interval {k i j : ℕ} (hij : i + j < k) (hkj : j + 2 ≤ k) :
    let hk : 0 < k := by omega
    let A : Finset (Fin k) := Finset.univ.filter fun x : Fin k ↦ i ≤ x.val ∧ x.val ≤ i + j
    let p := completeBipartite k hk A
    (∀ n < k, p.avoidCount n = n.factorial) ∧
      ∀ n ≥ k,
        (p.avoidCount n : ℤ) =
          ∑ l ∈ Finset.Icc 1 (j + 1),
            (-1 : ℤ) ^ (l - 1) * ((j + 1).choose l : ℤ) *
              ((k - j - 1).descFactorial l : ℤ) * (p.avoidCount (n - l) : ℤ) := by
  intro hk A p
  refine ⟨fun n hn ↦ p.avoidCount_of_lt (by simpa [p] using hn), fun n hnk ↦ ?_⟩
  have hA_card : A.card = j + 1 := by
    dsimp [A]; rw [card_filter_Icc_fin (by omega) hij]; omega
  let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ n - (j + 1) ≤ v.val
  have hL_card : L.card = j + 1 := by
    have hL_eq : L = Finset.univ.filter fun v : Fin n ↦ n - (j + 1) ≤ v.val ∧ v.val ≤ n - 1 := by
      ext v; simp [L]; omega
    rw [hL_eq, card_filter_Icc_fin (by omega) (by omega)]; omega
  let M : Finset (Fin n) := Finset.univ.filter fun pos : Fin n ↦
    i ≤ pos.val ∧ pos.val ≤ n - k + i + j
  let C : Finset (Fin n) := Finset.univ.filter fun pos : Fin n ↦
    pos.val < i ∨ n - k + i + j + 1 ≤ pos.val
  have hCM : C = Mᶜ := by
    ext pos
    simp only [C, M, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hC_card : C.card = k - j - 1 := by
    have hM_card : M.card = n - k + j + 1 := by
      dsimp [M]; rw [card_filter_Icc_fin (by omega) (by omega)]; omega
    rw [hCM, Finset.card_compl, Fintype.card_fin, hM_card]; omega
  have hcov : ∀ ω ∈ p.avoidFinset n, ∃ v ∈ L, ω.symm v ∈ C := by
    intro ω hω; by_contra! hall
    let Pmid : Finset (Fin n) := L.map ω.symm.toEmbedding
    have hP_card : Pmid.card = j + 1 := by rw [Finset.card_map, hL_card]
    let s : Fin (j + 1) ↪o Fin n := Pmid.orderEmbOfFin hP_card
    have hs_mem : ∀ m : Fin (j + 1), s m ∈ Pmid := fun m ↦ Pmid.orderEmbOfFin_mem hP_card m
    have hs_bounds : ∀ m : Fin (j + 1), i ≤ (s m).val ∧ (s m).val ≤ n - k + i + j := fun m ↦ by
      rcases Finset.mem_map.mp (hs_mem m) with ⟨v, hvL, hvs⟩
      have hnotC : ω.symm v ∉ C := hall v hvL
      change ω.symm v = s m at hvs; rw [hvs] at hnotC
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hnotC; omega
    let f : Fin k → Fin n := fun x ↦
      if x.val < i then ⟨x.val, by omega⟩
      else if h2 : x.val ≤ i + j then s ⟨x.val - i, by omega⟩
      else ⟨n - k + x.val, by omega⟩
    have hf_mono : StrictMono f := fun x y hxy ↦ by
      have hxy_val : x.val < y.val := hxy
      change (f x).val < (f y).val; dsimp only [f]
      split_ifs with hx1 hy1 hy2 hx2 hy1' hy2' hy1'' hy2'' <;> try (dsimp; omega)
      · have h0 := (hs_bounds ⟨y.val - i, by omega⟩).1; dsimp at h0 ⊢; omega
      · exact s.lt_iff_lt.mpr (by change x.val - i < y.val - i; omega)
      · have hj := (hs_bounds ⟨x.val - i, by omega⟩).2; dsimp at hj ⊢; omega
    let e : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono f hf_mono
    have hcon : ω.ContainsPosetPattern p := by
      rw [Equiv.Perm.containsPosetPattern_completeBipartite_iff]
      refine ⟨e, fun a ha b hb ↦ ?_⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hea : e a = s ⟨a.val - i, by omega⟩ := by
        change f a = _; dsimp only [f]; split_ifs with h1 h2 <;> first | rfl | omega
      have hωa : ω (e a) ∈ L := by
        rw [hea]
        rcases Finset.mem_map.mp (hs_mem ⟨a.val - i, by omega⟩) with ⟨v, hvL, hvs⟩
        change ω.symm v = s _ at hvs; rwa [← hvs, Equiv.apply_symm_apply]
      have heb_C : e b ∈ C := by
        change f b ∈ C; dsimp only [f]; split_ifs with hb1 hb2
        · simp [C, hb1]
        · omega
        · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hωb : ω (e b) ∉ L := fun hmem ↦ by
        have hnot := hall (ω (e b)) hmem
        rw [Equiv.symm_apply_apply] at hnot; exact hnot heb_C
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hωa hωb
      exact Fin.lt_def.mpr (by omega)
    exact (Equiv.Perm.avoidsPosetPattern_iff ω p).mp (mem_avoidFinset.mp hω) hcon
  have hback_V : ∀ V : Finset (Fin n), V ⊆ L →
      ∀ ω : Equiv.Perm (Fin n), (∀ v ∈ V, ω.symm v ∈ C) →
        (ω.eraseValues V).AvoidsPosetPattern p → ω.AvoidsPosetPattern p := by
    intro V hVL ω hVC herase
    rw [Equiv.Perm.avoidsPosetPattern_iff] at herase ⊢
    intro hcon; apply herase
    rcases (Equiv.Perm.containsPosetPattern_completeBipartite_iff hk A ω).mp hcon with ⟨e, he⟩
    refine contains_completeBipartite_eraseValues_of_notMem hk A he fun x hxV ↦ ?_
    by_cases hxA : x ∈ A
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hxA
      have hge := fin_orderEmb_val_ge e x
      have hle := fin_orderEmb_val_le e x
      have heC : e x ∈ C := by have h := hVC (ω (e x)) hxV; rwa [Equiv.symm_apply_apply] at h
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at heC; omega
    · have hsub : ∀ y ∈ insert x A, ω (e y) ∈ L := fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hyA
        · exact hVL hxV
        · have hv : (ω (e x)).val < (ω (e y)).val := he y hyA x hxA
          have hxL : ω (e x) ∈ L := hVL hxV
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hxL ⊢; omega
      have hinj : Function.Injective (fun y : Fin k ↦ ω (e y)) := ω.injective.comp e.injective
      have hcard := Finset.card_le_card_of_injOn _ hsub hinj.injOn
      rw [Finset.card_insert_of_notMem hxA, hA_card, hL_card] at hcard; omega
  let g : ℕ → ℕ := fun l ↦ (k - j - 1).descFactorial l * p.avoidCount (n - l)
  have hpie := Finset.card_filter_eq_sum_Icc_choose (p.avoidFinset n) L
    (fun ω v ↦ ω.symm v ∈ C) hcov g fun V hV ↦ by
      have hVL : V ⊆ L := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hV)
      have hcard := card_avoidFinset_filter_mem p V C (hback_V V hVL)
      rw [hC_card] at hcard
      exact Eq.trans (congrArg Finset.card (by ext ω; simp)) hcard
  rw [← avoidCount_def, hL_card] at hpie; rw [hpie]
  exact Finset.sum_congr rfl fun l _ ↦ by dsimp [g]; ring

/-- Integer cast of `m.descFactorial 1` as `(m : ℤ)`. -/
theorem descFactorial_one_int (m : ℕ) : ((m.descFactorial 1 : ℕ) : ℤ) = (m : ℤ) := by simp

/-- Integer cast of `m.descFactorial 2` as `(m : ℤ) * ((m : ℤ) - 1)`. -/
theorem descFactorial_two_int (m : ℕ) :
    ((m.descFactorial 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  rcases m with _ | m <;> simp [Nat.descFactorial_succ]; ring

private lemma descFactorial_three_int (m : ℕ) :
    ((m.descFactorial 3 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
  rcases m with _ | _ | m <;> simp [Nat.descFactorial_succ]; ring

/-- Specialization of the contiguous-interval complete bipartite recurrence to triples
`A = {i, i + 1, i + 2}` (`j = 2`, `4 ≤ k`, `i + 2 < k`). -/
theorem avoidCount_completeBipartite_triple {k i : ℕ} (hk : 4 ≤ k) (hi : i + 2 < k) :
    let hk0 : 0 < k := by omega
    let p := completeBipartite k hk0 {⟨i, by omega⟩, ⟨i + 1, by omega⟩, ⟨i + 2, by omega⟩}
    (∀ n < k, p.avoidCount n = n.factorial) ∧
      ∀ n ≥ k,
        (p.avoidCount n : ℤ) =
          3 * ((k : ℤ) - 3) * p.avoidCount (n - 1) -
            3 * ((k : ℤ) - 3) * ((k : ℤ) - 4) * p.avoidCount (n - 2) +
            ((k : ℤ) - 3) * ((k : ℤ) - 4) * ((k : ℤ) - 5) * p.avoidCount (n - 3) := by
  intro hk0 p
  have hA : ({⟨i, by omega⟩, ⟨i + 1, by omega⟩, ⟨i + 2, by omega⟩} : Finset (Fin k)) =
      Finset.univ.filter fun x : Fin k ↦ i ≤ x.val ∧ x.val ≤ i + 2 := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.ext_iff]; omega
  have hgen := avoidCount_completeBipartite_interval (k := k) (i := i) (j := 2) hi (by omega)
  dsimp only at hgen; rw [← hA] at hgen
  refine ⟨hgen.1, fun n hn ↦ ?_⟩
  have hrec := hgen.2 n hn
  have hicc : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  rw [hicc] at hrec
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton] at hrec
  rw [descFactorial_one_int, descFactorial_two_int, descFactorial_three_int] at hrec
  have hk3 : ((k - 2 - 1 : ℕ) : ℤ) = (k : ℤ) - 3 := by omega
  rw [hk3] at hrec; norm_num at hrec; linarith

/-- Recurrence for complete bipartite POPs `p = (A / B)` of length `k ≥ 3` with adjacent pair
`A = {i, i + 1}` (`i + 1 < k`). -/
theorem avoidCount_completeBipartite_pair_adj {k i : ℕ} (hk : 3 ≤ k) (hi : i + 1 < k) :
    let hk0 : 0 < k := by omega
    let p := completeBipartite k hk0 {⟨i, by omega⟩, ⟨i + 1, by omega⟩}
    (∀ n < k, p.avoidCount n = n.factorial) ∧
      ∀ n ≥ k,
        (p.avoidCount n : ℤ) =
          2 * ((k : ℤ) - 2) * p.avoidCount (n - 1) -
            ((k : ℤ) - 2) * ((k : ℤ) - 3) * p.avoidCount (n - 2) := by
  intro hk0 p
  have hA : ({⟨i, by omega⟩, ⟨i + 1, by omega⟩} : Finset (Fin k)) =
      Finset.univ.filter fun x : Fin k ↦ i ≤ x.val ∧ x.val ≤ i + 1 := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.ext_iff]; omega
  have hgen := avoidCount_completeBipartite_interval (k := k) (i := i) (j := 1) hi (by omega)
  dsimp only at hgen; rw [← hA] at hgen
  refine ⟨hgen.1, fun n hn ↦ ?_⟩
  have hrec := hgen.2 n hn
  have hicc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hicc] at hrec
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton] at hrec
  rw [descFactorial_one_int, descFactorial_two_int] at hrec
  have hk2 : ((k - 1 - 1 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
  rw [hk2] at hrec; norm_num at hrec; linarith

/-- One-step recurrence `a(n) = (k - 1) a(n - 1)` (`n ≥ k`) for singleton-part complete bipartite
POPs of length `k ≥ 2` (`j = 0` specialization of the interval recurrence). -/
theorem avoidCount_completeBipartite_singleton_succ {k : ℕ} (hk : 2 ≤ k) (x₁ : Fin k)
    {n : ℕ} (hn : k ≤ n) :
    (completeBipartite k (by omega) {x₁}).avoidCount n =
      (k - 1) * (completeBipartite k (by omega) {x₁}).avoidCount (n - 1) := by
  have hA : ({x₁} : Finset (Fin k)) =
      Finset.univ.filter fun x : Fin k ↦ x₁.val ≤ x.val ∧ x.val ≤ x₁.val + 0 := by
    ext x; simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff]; omega
  have hgen := avoidCount_completeBipartite_interval (k := k) (i := x₁.val) (j := 0)
    (by omega) (by omega)
  dsimp only at hgen; rw [← hA] at hgen
  have hrec := hgen.2 n hn
  have hicc : Finset.Icc (1 : ℕ) 1 = {1} := by decide
  rw [hicc, Finset.sum_singleton, descFactorial_one_int] at hrec
  norm_num at hrec; exact_mod_cast hrec

/-- Closed-form avoidance count for singleton-part complete bipartite POPs `completeBipartite k hk
{x₁}` for all `k ≥ 1`, `x₁ : Fin k`, and `n ≥ 0`. -/
theorem avoidCount_completeBipartite_singleton {k : ℕ} (hk : 0 < k) (x₁ : Fin k) (n : ℕ) :
    (completeBipartite k hk {x₁}).avoidCount n =
      if n < k then n.factorial else (k - 1).factorial * (k - 1) ^ (n - k + 1) := by
  split_ifs with hlt
  · exact (completeBipartite k hk {x₁}).avoidCount_of_lt (by simpa using hlt)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hk1 | hk2
    · subst hk1
      have hx1 : ({x₁} : Finset (Fin 1)) = Finset.univ := by
        ext y; fin_cases x₁; fin_cases y; simp
      have hnpos : 0 < n := by omega
      have hzero : (completeBipartite 1 hk {x₁}).avoidCount n = 0 := by
        rw [avoidCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro ω hω
        rw [mem_avoidFinset, Equiv.Perm.avoidsPosetPattern_iff,
          Equiv.Perm.containsPosetPattern_completeBipartite_iff] at hω
        exact hω ⟨OrderEmbedding.ofStrictMono (fun _ ↦ ⟨0, hnpos⟩) fun a b hab ↦ by
            fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _),
          fun _ _ b hb ↦ absurd (Finset.mem_univ b) (hx1 ▸ hb)⟩
      have hexp : n - 1 + 1 = n := by omega
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      rw [hzero, hexp, zero_pow (Nat.ne_of_gt hnpos), mul_zero]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = k + m := ⟨n - k, by omega⟩
      clear hlt
      induction m with
      | zero =>
        rw [Nat.add_zero, avoidCount_completeBipartite_singleton_succ hk2 x₁ le_rfl]
        rw [(completeBipartite k hk {x₁}).avoidCount_of_lt (by simp; omega)]
        have hsub : k - k + 1 = 1 := by omega
        rw [hsub, pow_one, mul_comm]
      | succ m ih =>
        have hrec :=
          avoidCount_completeBipartite_singleton_succ hk2 x₁ (n := k + (m + 1)) (by omega)
        have hpred : k + (m + 1) - 1 = k + m := by omega
        have hexp : k + (m + 1) - k + 1 = (k + m - k + 1) + 1 := by omega
        rw [hrec, hpred, ih, hexp, pow_succ]; ring

/-- Coefficient extraction for shifted finite polynomials
`∑ i ∈ Finset.range m, C (f i) * X ^ (i + d)`. -/
theorem coeff_sum_range_C_mul_X_pow (m : ℕ) (f : ℕ → ℚ) (d n : ℕ) :
    PowerSeries.coeff n
        (∑ i ∈ Finset.range m,
          PowerSeries.C (f i) * (PowerSeries.X : PowerSeries ℚ) ^ (i + d)) =
      if d ≤ n ∧ n < m + d then f (n - d) else 0 := by
  rw [map_sum]; simp_rw [PowerSeries.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single (n - d)]
    · have heq : n - d + d = n := by omega
      simp [heq]
    · intro b _ hb; have hne : n ≠ b + d := by omega
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; have hne : n ≠ i + d := by omega
    simp [hne]

/-- Polynomial-multiplied ordinary generating function identity for singleton-part complete
bipartite POPs `completeBipartite k hk {x₁}`. -/
theorem mul_avoidOgf_completeBipartite_singleton {k : ℕ} (hk : 0 < k) (x₁ : Fin k) :
    let c : ℚ := ((k - 1 : ℕ) : ℚ)
    let P : PowerSeries ℚ :=
      ∑ i ∈ Finset.range k, PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ i
    (1 - PowerSeries.C c * PowerSeries.X) * ((completeBipartite k hk {x₁}).avoidOgf - P) =
      PowerSeries.C (((k - 1) * (k - 1).factorial : ℚ)) * PowerSeries.X ^ k := by
  intro c P
  let p := completeBipartite k hk {x₁}
  have hdiff : ∀ n : ℕ, PowerSeries.coeff n (p.avoidOgf - P) =
      if n < k then 0 else ((k - 1).factorial : ℚ) * c ^ (n - k + 1) := fun n ↦ by
    have hP : PowerSeries.coeff n P = if n < k then (n.factorial : ℚ) else 0 := by
      simpa only [Nat.add_zero, Nat.zero_le, true_and, Nat.sub_zero] using
        coeff_sum_range_C_mul_X_pow k (fun i ↦ (i.factorial : ℚ)) 0 n
    rw [map_sub, p.coeff_avoidOgf, hP, avoidCount_completeBipartite_singleton hk x₁ n]
    split_ifs with hlt
    · simp
    · push_cast [c]; ring
  ext n
  have expand : (1 - PowerSeries.C c * PowerSeries.X) * (p.avoidOgf - P) =
      (p.avoidOgf - P) - PowerSeries.C c * (PowerSeries.X ^ 1 * (p.avoidOgf - P)) := by
    rw [pow_one]; ring
  rw [expand, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases h1 : 1 ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, hdiff n, hdiff (n - 1),
      PowerSeries.coeff_C_mul_X_pow]
    split_ifs <;> try omega
    · ring
    · have hsub : n - k + 1 = 1 := by omega
      have hc : c = (k : ℚ) - 1 := by simp [c, Nat.cast_sub hk]
      rw [hsub, pow_one, hc]; ring
    · have hexp : n - k + 1 = (n - 1 - k + 1) + 1 := by omega
      rw [hexp, pow_succ]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, hdiff n, PowerSeries.coeff_C_mul_X_pow]
    split_ifs <;> try omega
    ring

/-- Ordinary generating function for singleton-part complete bipartite POPs
`completeBipartite k hk {x₁}` (`k ≥ 1`). -/
theorem avoidOgf_completeBipartite_singleton {k : ℕ} (hk : 0 < k) (x₁ : Fin k) :
    (completeBipartite k hk {x₁}).avoidOgf =
      PowerSeries.C (((k - 1) * (k - 1).factorial : ℚ)) * PowerSeries.X ^ k *
          (1 - PowerSeries.C ((k - 1 : ℕ) : ℚ) * PowerSeries.X)⁻¹ +
        ∑ i ∈ Finset.range k, PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ i := by
  let c : ℚ := ((k - 1 : ℕ) : ℚ)
  let Q : PowerSeries ℚ := 1 - PowerSeries.C c * PowerSeries.X
  let P : PowerSeries ℚ :=
    ∑ i ∈ Finset.range k, PowerSeries.C (i.factorial : ℚ) * PowerSeries.X ^ i
  let F : PowerSeries ℚ := (completeBipartite k hk {x₁}).avoidOgf
  have hinv : Q * Q⁻¹ = 1 := PowerSeries.mul_inv_cancel Q (by simp [Q])
  have hmul : Q * (F - P) =
      PowerSeries.C (((k - 1) * (k - 1).factorial : ℚ)) * PowerSeries.X ^ k :=
    mul_avoidOgf_completeBipartite_singleton hk x₁
  have hsub : F - P =
      PowerSeries.C (((k - 1) * (k - 1).factorial : ℚ)) * PowerSeries.X ^ k * Q⁻¹ := by
    calc
      F - P = (F - P) * (Q * Q⁻¹) := by rw [hinv, mul_one]
      _ = Q * (F - P) * Q⁻¹ := by ring
      _ = PowerSeries.C (((k - 1) * (k - 1).factorial : ℚ)) * PowerSeries.X ^ k * Q⁻¹ := by
          rw [hmul]
  calc
    F = F - P + P := (sub_add_cancel F P).symm
    _ = PowerSeries.C (((k - 1) * (k - 1).factorial : ℚ)) * PowerSeries.X ^ k * Q⁻¹ + P := by
        rw [hsub]

end IntervalCompleteBipartiteAndSingleton

end Papers.arxiv_2204_08936
