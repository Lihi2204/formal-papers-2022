module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Jin, István Tomon, "Ramsey numbers
   of semi-algebraic and semi-linear hypergraphs", arXiv:2208.01010,
   https://arxiv.org/abs/2208.01010, DOI: https://doi.org/10.1016/j.jctb.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01010.DominationBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer Matrices and Domination Hypergraphs

This module formalizes the main clique-existence theorems of Section 3.3 ("Integer matrices and
domination hypergraphs", Lemmas 14 and 15) of Jin and Tomon, *Ramsey numbers of semi-algebraic and
semi-linear hypergraphs* (`arXiv:2208.01010`), under standard Lean axioms. Core definitions, the
concrete `3 × 5` matrix example from Figure 1, and reusable reduction helpers are defined and
re-exported from `Papers.arxiv_2208_01010.DominationBase`.

## Main declarations

- `Papers.arxiv_2208_01010.exists_dominationMonoClique_heterogeneous`
- `Papers.arxiv_2208_01010.exists_dominationMonoClique`

## Source correspondence

Source file: `main.tex` (`arXiv:2208.01010v2`).

- Section 3.3 and Figure 1 (`fig:domination-coloring`): in `DominationBase.lean`.
- Lemma 15 (`lemma:domination2`): `exists_dominationMonoClique_heterogeneous`.
- Lemma 14 (`lemma:domination`): `exists_dominationMonoClique`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_01010

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Induction and main clique-existence theorems -/

section DominationLemma


/-- Mixed increasing/decreasing reduction step under `(*)`: if `P ℓ` is neither row-increasing
nor row-decreasing, we pass to a submatrix of width `N' ≥ N / 3` and total height `R' < R`. -/
private lemma reduce_mixed_matrix {k R N : ℕ} (r : Fin k → ℕ) (hr : ∀ i, 1 ≤ r i)
    (hR : ∑ i, r i = R) (hN8 : 8 ≤ N)
    (P : ∀ i : Fin k, Matrix (Fin (r i)) (Fin N) ℤ) (h : Fin k → ℤ)
    (hmono : ∀ i, (P i).IsRowMonotone) (hstar : ∀ i q, ∃ j, h i + 4 ≤ P i j q)
    (ℓ : Fin k) (hnotInc : ¬ (P ℓ).IsRowIncreasing) (hnotDec : ¬ (P ℓ).IsRowDecreasing) :
    ∃ (r' : Fin k → ℕ) (R' N' : ℕ) (φ : Fin N' ↪o Fin N)
      (P' : ∀ i : Fin k, Matrix (Fin (r' i)) (Fin N') ℤ),
      (∀ i, 1 ≤ r' i) ∧ ∑ i, r' i = R' ∧ R' < R ∧ 1 ≤ N' ∧ N ≤ 3 * N' ∧
      (∀ i, (P' i).IsRowMonotone) ∧ (∀ i q, ∃ j, h i + 4 ≤ P' i j q) ∧
      ∀ (C' : Finset (Fin N')) (col' : ∀ i, Fin (r' i + 1)),
        (∀ i, IsDominationMonoClique (P' i) (h i) C' (col' i)) →
        ∃ col : ∀ i, Fin (r i + 1),
          ∀ i, IsDominationMonoClique (P i) (h i) (C'.image φ) (col i) := by
  classical
  let I : Finset (Fin (r ℓ)) := univ.filter fun i ↦ StrictMono (P ℓ i)
  let J : Finset (Fin (r ℓ)) := univ.filter fun i ↦ ¬ StrictMono (P ℓ i)
  have hJ_anti : ∀ i ∈ J, StrictAnti (P ℓ i) := fun i hi ↦
    (Matrix.isRowMonotone_iff.mp (hmono ℓ) i).resolve_left (mem_filter.mp hi).2
  have hI_ne : I.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    apply hnotDec
    rw [Matrix.isRowDecreasing_iff]
    intro i
    refine hJ_anti i (mem_filter.mpr ⟨mem_univ i, fun hsm ↦ ?_⟩)
    have : i ∈ I := mem_filter.mpr ⟨mem_univ i, hsm⟩
    rw [hemp] at this
    exact notMem_empty i this
  have hJ_ne : J.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    apply hnotInc
    rw [Matrix.isRowIncreasing_iff]
    intro i
    by_contra hnsm
    have : i ∈ J := mem_filter.mpr ⟨mem_univ i, hnsm⟩
    rw [hemp] at this
    exact notMem_empty i this
  have hIJ_card : #I + #J = r ℓ := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (r ℓ))))
      (p := fun i ↦ StrictMono (P ℓ i))
    simpa [I, J] using this
  let m : Fin N → ℤ := fun q ↦ I.sup' hI_ne (fun i ↦ P ℓ i q)
  let m' : Fin N → ℤ := fun q ↦ J.sup' hJ_ne (fun i ↦ P ℓ i q)
  have hm_mono : StrictMono m := fun a b hab ↦ by
    rcases exists_mem_eq_sup' hI_ne (fun i ↦ P ℓ i a) with ⟨i, hi, hia⟩
    change I.sup' hI_ne (fun i ↦ P ℓ i a) < I.sup' hI_ne (fun i ↦ P ℓ i b)
    rw [hia]
    exact lt_of_lt_of_le ((mem_filter.mp hi).2 hab) (le_sup' (fun i ↦ P ℓ i b) hi)
  have hm'_anti : StrictAnti m' := fun a b hab ↦ by
    rcases exists_mem_eq_sup' hJ_ne (fun i ↦ P ℓ i b) with ⟨i, hi, hib⟩
    change J.sup' hJ_ne (fun i ↦ P ℓ i b) < J.sup' hJ_ne (fun i ↦ P ℓ i a)
    rw [hib]
    exact lt_of_lt_of_le (hJ_anti i hi hab) (le_sup' (fun i ↦ P ℓ i a) hi)
  let Sgt : Finset (Fin N) := univ.filter fun q ↦ m' q < m q
  let q₀ : ℕ := if hS : Sgt.Nonempty then (Sgt.min' hS).1 else N
  have hq₀_le : q₀ ≤ N := by
    dsimp only [q₀]; split_ifs with hS
    · exact le_of_lt (Sgt.min' hS).2
    · exact le_rfl
  have hlt_q₀ : ∀ q : Fin N, q.1 < q₀ → m q ≤ m' q := by
    intro q hq
    by_contra hgt; push Not at hgt
    have hqmem : q ∈ Sgt := mem_filter.mpr ⟨mem_univ q, hgt⟩
    have hS : Sgt.Nonempty := ⟨q, hqmem⟩
    have hmin : (Sgt.min' hS).1 ≤ q.1 := min'_le Sgt q hqmem
    have hq₀eq : q₀ = (Sgt.min' hS).1 := by dsimp only [q₀]; split_ifs; rfl
    omega
  by_cases hq₀_big : N / 2 < q₀
  · -- Subcase A1: keep columns `0 .. q₀ - 2` (`N' = q₀ - 1`) and decreasing rows `J`.
    let N' : ℕ := q₀ - 1
    let φ : Fin N' ↪o Fin N :=
      OrderEmbedding.ofStrictMono (fun u ↦ ⟨u.1, by omega⟩) (fun _ _ hab ↦ hab)
    let σ : Fin #J ↪o Fin (r ℓ) := J.orderEmbOfFin rfl
    let a : Fin N := ⟨q₀ - 2, by omega⟩
    let b : Fin N := ⟨q₀ - 1, by omega⟩
    have hab : a < b := Fin.lt_def.mpr (by change q₀ - 2 < q₀ - 1; omega)
    have hma_le : m a + 2 ≤ m' a := by
      have := hm_mono hab
      have := hlt_q₀ b (by change q₀ - 1 < q₀; omega)
      have := hm'_anti hab
      omega
    have hℓdec : ((P ℓ).submatrix σ φ).IsRowDecreasing := by
      rw [Matrix.isRowDecreasing_iff]
      intro u x y hxy
      exact hJ_anti (σ u) (orderEmbOfFin_mem J rfl u) (φ.strictMono hxy)
    have hℓstar : ∀ u : Fin N', ∃ v : Fin #J, h ℓ + 4 ≤ P ℓ (σ v) (φ u) := by
      intro u
      rcases hstar ℓ (φ u) with ⟨j, hj⟩
      by_cases hjJ : j ∈ J
      · rcases (by rw [range_orderEmbOfFin]; exact hjJ : j ∈ Set.range σ) with ⟨v, hv⟩
        exact ⟨v, by rwa [hv]⟩
      · have hjI : j ∈ I := by
          rw [mem_filter] at hjJ ⊢; push Not at hjJ; exact ⟨mem_univ j, hjJ (mem_univ j)⟩
        rcases exists_mem_eq_sup' hJ_ne (fun t ↦ P ℓ t (φ u)) with ⟨j', hj'J, hj'eq⟩
        change m' (φ u) = P ℓ j' (φ u) at hj'eq
        rcases (by rw [range_orderEmbOfFin]; exact hj'J : j' ∈ Set.range σ) with ⟨v, hv⟩
        have h1 : P ℓ j (φ u) ≤ m (φ u) := le_sup' (fun t ↦ P ℓ t (φ u)) hjI
        have h2 : m (φ u) ≤ m a := hm_mono.monotone (Fin.le_def.mpr (by change u.1 ≤ q₀ - 2; omega))
        have h3 : m' a ≤ m' (φ u) :=
          hm'_anti.antitone (Fin.le_def.mpr (by change u.1 ≤ q₀ - 2; omega))
        exact ⟨v, by rw [hv]; omega⟩
    have hℓdom : ∀ q : Fin (r ℓ) → Fin N', StrictMono q →
        ∀ t : Fin (r ℓ), (∀ v : Fin #J, σ v ≠ t) →
          ∃ v : Fin #J, P ℓ t (φ (q t)) + 2 ≤ P ℓ (σ v) (φ (q (σ v))) := by
      intro q _ t ht
      have htI : t ∈ I := by
        have htnotJ : t ∉ J := fun hJ ↦ by
          rcases (by rw [range_orderEmbOfFin]; exact hJ : t ∈ Set.range σ) with ⟨v, hv⟩
          exact ht v hv
        rw [mem_filter] at htnotJ ⊢; push Not at htnotJ; exact ⟨mem_univ t, htnotJ (mem_univ t)⟩
      rcases exists_mem_eq_sup' hJ_ne (fun s ↦ P ℓ s a) with ⟨j', hj'J, hj'eq⟩
      change m' a = P ℓ j' a at hj'eq
      rcases (by rw [range_orderEmbOfFin]; exact hj'J : j' ∈ Set.range σ) with ⟨v, hv⟩
      have h1 : P ℓ t (φ (q t)) ≤ m (φ (q t)) := le_sup' (fun s ↦ P ℓ s (φ (q t))) htI
      have h2 : m (φ (q t)) ≤ m a :=
        hm_mono.monotone (Fin.le_def.mpr (by change (q t).1 ≤ q₀ - 2; omega))
      have h3 : P ℓ j' a ≤ P ℓ j' (φ (q (σ v))) :=
        (hJ_anti j' hj'J).antitone (Fin.le_def.mpr (by change (q (σ v)).1 ≤ q₀ - 2; omega))
      exact ⟨v, by rw [hv] at h3 ⊢; omega⟩
    have hJlt : #J < r ℓ := by have := hI_ne.card_pos; omega
    rcases reduce_update_row_submatrix r hr P h hmono hstar ℓ hJ_ne.card_pos hJlt φ σ
        (Or.inr hℓdec) hℓstar hℓdom with ⟨r', P', hr'pos, hsum, hmono', hstar', hlift⟩
    exact ⟨r', ∑ i, r' i, N', φ, P', hr'pos, rfl, by omega, by omega, by omega,
      hmono', hstar', hlift⟩
  · -- Subcase A2: `q₀ ≤ N / 2`, keep columns `q₀ + 1 .. N - 1` (`N' = N - q₀ - 1`) and rows `I`.
    push Not at hq₀_big
    have hq₀_lt : q₀ < N := by omega
    have hS_ne : Sgt.Nonempty := by
      by_contra hemp
      have hq₀N : q₀ = N := by dsimp only [q₀]; split_ifs; rfl
      omega
    have hq₀_eq : q₀ = (Sgt.min' hS_ne).1 := by dsimp only [q₀]; split_ifs; rfl
    have hq₀_gt : m' ⟨q₀, hq₀_lt⟩ < m ⟨q₀, hq₀_lt⟩ := by
      have heq : (⟨q₀, hq₀_lt⟩ : Fin N) = Sgt.min' hS_ne := Fin.ext hq₀_eq
      rw [heq]; exact (mem_filter.mp (min'_mem Sgt hS_ne)).2
    let N' : ℕ := N - q₀ - 1
    let φ : Fin N' ↪o Fin N :=
      OrderEmbedding.ofStrictMono (fun u ↦ ⟨q₀ + 1 + u.1, by omega⟩)
        (fun a b hab ↦ Fin.lt_def.mpr (by change q₀ + 1 + a.1 < q₀ + 1 + b.1; omega))
    let σ : Fin #I ↪o Fin (r ℓ) := I.orderEmbOfFin rfl
    let a : Fin N := ⟨q₀ + 1, by omega⟩
    have hq₀a : (⟨q₀, hq₀_lt⟩ : Fin N) < a := Fin.lt_def.mpr (by change q₀ < q₀ + 1; omega)
    have hma_le : m' a + 2 ≤ m a := by
      have := hm'_anti hq₀a
      have := hm_mono hq₀a
      omega
    have hℓinc : ((P ℓ).submatrix σ φ).IsRowIncreasing := by
      rw [Matrix.isRowIncreasing_iff]
      intro u x y hxy
      exact (mem_filter.mp (orderEmbOfFin_mem I rfl u)).2 (φ.strictMono hxy)
    have hℓstar : ∀ u : Fin N', ∃ v : Fin #I, h ℓ + 4 ≤ P ℓ (σ v) (φ u) := by
      intro u
      rcases hstar ℓ (φ u) with ⟨j, hj⟩
      by_cases hjI : j ∈ I
      · rcases (by rw [range_orderEmbOfFin]; exact hjI : j ∈ Set.range σ) with ⟨v, hv⟩
        exact ⟨v, by rwa [hv]⟩
      · have hjJ : j ∈ J := by
          rw [mem_filter] at hjI ⊢; push Not at hjI; exact ⟨mem_univ j, hjI (mem_univ j)⟩
        rcases exists_mem_eq_sup' hI_ne (fun t ↦ P ℓ t (φ u)) with ⟨j', hj'I, hj'eq⟩
        change m (φ u) = P ℓ j' (φ u) at hj'eq
        rcases (by rw [range_orderEmbOfFin]; exact hj'I : j' ∈ Set.range σ) with ⟨v, hv⟩
        have h1 : P ℓ j (φ u) ≤ m' (φ u) := le_sup' (fun t ↦ P ℓ t (φ u)) hjJ
        have h2 : m' (φ u) ≤ m' a :=
          hm'_anti.antitone (Fin.le_def.mpr (by change q₀ + 1 ≤ q₀ + 1 + u.1; omega))
        have h3 : m a ≤ m (φ u) :=
          hm_mono.monotone (Fin.le_def.mpr (by change q₀ + 1 ≤ q₀ + 1 + u.1; omega))
        exact ⟨v, by rw [hv]; omega⟩
    have hℓdom : ∀ q : Fin (r ℓ) → Fin N', StrictMono q →
        ∀ t : Fin (r ℓ), (∀ v : Fin #I, σ v ≠ t) →
          ∃ v : Fin #I, P ℓ t (φ (q t)) + 2 ≤ P ℓ (σ v) (φ (q (σ v))) := by
      intro q _ t ht
      have htJ : t ∈ J := by
        have htnotI : t ∉ I := fun hI ↦ by
          rcases (by rw [range_orderEmbOfFin]; exact hI : t ∈ Set.range σ) with ⟨v, hv⟩
          exact ht v hv
        rw [mem_filter] at htnotI ⊢; push Not at htnotI; exact ⟨mem_univ t, htnotI (mem_univ t)⟩
      rcases exists_mem_eq_sup' hI_ne (fun s ↦ P ℓ s a) with ⟨j', hj'I, hj'eq⟩
      change m a = P ℓ j' a at hj'eq
      rcases (by rw [range_orderEmbOfFin]; exact hj'I : j' ∈ Set.range σ) with ⟨v, hv⟩
      have h1 : P ℓ t (φ (q t)) ≤ m' (φ (q t)) := le_sup' (fun s ↦ P ℓ s (φ (q t))) htJ
      have h2 : m' (φ (q t)) ≤ m' a :=
        hm'_anti.antitone (Fin.le_def.mpr (by change q₀ + 1 ≤ q₀ + 1 + (q t).1; omega))
      have h3 : P ℓ j' a ≤ P ℓ j' (φ (q (σ v))) :=
        (mem_filter.mp hj'I).2.monotone
          (Fin.le_def.mpr (by change q₀ + 1 ≤ q₀ + 1 + (q (σ v)).1; omega))
      exact ⟨v, by rw [hv] at h3 ⊢; omega⟩
    have hIlt : #I < r ℓ := by have := hJ_ne.card_pos; omega
    rcases reduce_update_row_submatrix r hr P h hmono hstar ℓ hI_ne.card_pos hIlt φ σ
        (Or.inl hℓinc) hℓstar hℓdom with ⟨r', P', hr'pos, hsum, hmono', hstar', hlift⟩
    exact ⟨r', ∑ i, r' i, N', φ, P', hr'pos, rfl, by omega, by omega, by omega,
      hmono', hstar', hlift⟩

/-- Case 3 of the `(*)` induction: when every matrix is row-increasing or row-decreasing and all
thresholds `s_{ℓ, q}` lie within `N^α` of `q`, the periodic set `{p * z | p ∈ Ico 2 (N / z)}`
is a common monochromatic clique of the desired size. -/
private lemma case3_periodic_clique {k R N : ℕ} (hk : 1 ≤ k) (hR2 : 2 ≤ R) (hRk : k < R)
    (r : Fin k → ℕ) (hr2 : ∀ i, 2 ≤ r i) (hN : 9 ^ R ≤ N)
    (P : ∀ i : Fin k, Matrix (Fin (r i)) (Fin N) ℤ) (h : Fin k → ℤ)
    (hallMono : ∀ i, (P i).IsRowIncreasing ∨ (P i).IsRowDecreasing)
    (hstar : ∀ i q, ∃ j, h i + 4 ≤ P i j q)
    (hIncBound : ∀ (ℓ : Fin k) (q : Fin N), (P ℓ).IsRowIncreasing →
      let lastℓ : Fin (r ℓ) := ⟨r ℓ - 1, by have := hr2 ℓ; omega⟩
      let A := univ.filter fun s : Fin N ↦ ∃ i : Fin (r ℓ), i < lastℓ ∧ P ℓ lastℓ q ≤ P ℓ i s
      let s := if hA : A.Nonempty then (A.min' hA).1 else N - 1
      (q.1 : ℝ) - (s : ℝ) ≤ (N : ℝ) ^ (((R - k : ℕ) : ℝ) / ((R - k + 1 : ℕ) : ℝ)))
    (hDecBound : ∀ (ℓ : Fin k) (q : Fin N), (P ℓ).IsRowDecreasing →
      let firstℓ : Fin (r ℓ) := ⟨0, by have := hr2 ℓ; omega⟩
      let B := univ.filter fun s : Fin N ↦ ∃ i : Fin (r ℓ), firstℓ < i ∧ P ℓ firstℓ q ≤ P ℓ i s
      let s := if hB : B.Nonempty then (B.max' hB).1 else 0
      (s : ℝ) - (q.1 : ℝ) ≤ (N : ℝ) ^ (((R - k : ℕ) : ℝ) / ((R - k + 1 : ℕ) : ℝ))) :
    ∃ (C : Finset (Fin N)) (col : ∀ i, Fin (r i + 1)),
      (∀ i, IsDominationMonoClique (P i) (h i) C (col i)) ∧
      (1 / (3 : ℝ) ^ R) * (N : ℝ) ^ (1 / ((R - k + 1 : ℕ) : ℝ)) ≤ (C.card : ℝ) := by
  classical
  set α : ℝ := ((R - k : ℕ) : ℝ) / ((R - k + 1 : ℕ) : ℝ)
  let z : ℕ := Nat.ceil ((N : ℝ) ^ α) + 2
  have hz_ge2 : (N : ℝ) ^ α + 2 ≤ (z : ℝ) := by
    have := Nat.le_ceil ((N : ℝ) ^ α)
    have hzcast : (z : ℝ) = (Nat.ceil ((N : ℝ) ^ α) : ℝ) + 2 := by simp [z]
    linarith
  have hzpos : 0 < z := by omega
  let C : Finset (Fin N) :=
    (Ico 2 (N / z)).attach.image fun p ↦
      ⟨p.1 * z, by
        have hp : p.1 < N / z := (mem_Ico.mp p.2).2
        have hmul : (p.1 + 1) * z ≤ (N / z) * z := Nat.mul_le_mul_right z hp
        have hdiv : (N / z) * z ≤ N := Nat.div_mul_le_self N z
        nlinarith⟩
  have hC_card : #C = N / z - 2 := by
    rw [card_image_of_injective]
    · rw [card_attach, Nat.card_Ico]
    · intro a b hab
      exact Subtype.ext (Nat.eq_of_mul_eq_mul_right hzpos (congrArg Fin.val hab))
  let col : ∀ i : Fin k, Fin (r i + 1) := fun i ↦
    if (P i).IsRowIncreasing then
      (⟨r i - 1, by have := hr2 i; omega⟩ : Fin (r i)).succ
    else
      (⟨0, by have := hr2 i; omega⟩ : Fin (r i)).succ
  refine ⟨C, col, ?_, by rw [hC_card]; exact case3_card_bound hR2 hk hRk hN⟩
  intro ℓ
  dsimp only [col]
  split_ifs with hincℓ
  · let lastℓ : Fin (r ℓ) := ⟨r ℓ - 1, by have := hr2 ℓ; omega⟩
    rw [isDominationMonoClique_iff_strictMono]
    intro q hq hmem
    rw [dominationColor_eq_some_succ_iff]
    change h ℓ + 4 ≤ P ℓ lastℓ (q lastℓ) ∧
      ∀ i ≠ lastℓ, P ℓ i (q i) + 2 ≤ P ℓ lastℓ (q lastℓ)
    have hdivz : ∀ i : Fin (r ℓ), ∃ p : ℕ, 2 ≤ p ∧ p < N / z ∧ (q i).1 = p * z := fun i ↦ by
      rcases mem_image.mp (hmem i) with ⟨⟨p, hp⟩, -, hpq⟩
      exact ⟨p, (mem_Ico.mp hp).1, (mem_Ico.mp hp).2, congrArg Fin.val hpq.symm⟩
    choose p hp2 hpN hpq using hdivz
    have hp_mono : StrictMono p := fun a b hab ↦
      Nat.lt_of_mul_lt_mul_right (by rw [← hpq a, ← hpq b]; exact hq hab)
    have hqlast_ge : z ≤ (q lastℓ).1 := by rw [hpq lastℓ]; have := hp2 lastℓ; nlinarith
    let qprev : Fin N := ⟨(q lastℓ).1 - 1, by have := (q lastℓ).2; omega⟩
    let x : Fin N := ⟨(q lastℓ).1 - z, by have := (q lastℓ).2; omega⟩
    let A := univ.filter fun y : Fin N ↦ ∃ i' : Fin (r ℓ), i' < lastℓ ∧ P ℓ lastℓ qprev ≤ P ℓ i' y
    have hx_lt_s : x.1 < if hA : A.Nonempty then (A.min' hA).1 else N - 1 := by
      have hgap := hIncBound ℓ qprev hincℓ
      have hqprev_c : (qprev.1 : ℝ) + 1 = ((q lastℓ).1 : ℝ) := by
        exact_mod_cast (by change (q lastℓ).1 - 1 + 1 = (q lastℓ).1; omega)
      have hx_c : (x.1 : ℝ) + (z : ℝ) = ((q lastℓ).1 : ℝ) := by
        exact_mod_cast (by change (q lastℓ).1 - z + z = (q lastℓ).1; omega)
      have hlt : (x.1 : ℝ) < ((if hA : A.Nonempty then (A.min' hA).1 else N - 1 : ℕ) : ℝ) := by
        linarith
      exact_mod_cast hlt
    have hx_dom : ∀ i : Fin (r ℓ), i < lastℓ → P ℓ i x + 2 ≤ P ℓ lastℓ (q lastℓ) := by
      intro i hi
      have hstep1 : P ℓ i x < P ℓ lastℓ qprev := by
        by_contra hge; push Not at hge
        have hxA : x ∈ A := mem_filter.mpr ⟨mem_univ x, ⟨i, hi, hge⟩⟩
        have hAne : A.Nonempty := ⟨x, hxA⟩
        have hmin : (A.min' hAne).1 ≤ x.1 := min'_le A x hxA
        have hlt_min : x.1 < (A.min' hAne).1 := by split_ifs at hx_lt_s; exact hx_lt_s
        omega
      have hstep2 : P ℓ lastℓ qprev < P ℓ lastℓ (q lastℓ) :=
        (Matrix.isRowIncreasing_iff.mp hincℓ lastℓ) (Fin.lt_def.mpr (by
          change (q lastℓ).1 - 1 < (q lastℓ).1; omega))
      omega
    constructor
    · rcases hstar ℓ x with ⟨i, hi⟩
      by_cases hilast : i < lastℓ
      · have := hx_dom i hilast; omega
      · have hiEq : i = lastℓ := Fin.ext (by
          change i.1 = r ℓ - 1; have := i.2; have : ¬ i.1 < r ℓ - 1 := hilast; omega)
        subst hiEq
        have hle : P ℓ lastℓ x ≤ P ℓ lastℓ (q lastℓ) :=
          (Matrix.isRowIncreasing_iff.mp hincℓ lastℓ).monotone
            (Fin.le_def.mpr (by change (q lastℓ).1 - z ≤ (q lastℓ).1; omega))
        omega
    · intro i hi
      have hilt : i < lastℓ := Fin.lt_def.mpr (by
        change i.1 < r ℓ - 1; have := i.2
        have hne : i.1 ≠ r ℓ - 1 := fun hEq ↦ hi (Fin.ext hEq); omega)
      have hqi_le : q i ≤ x := Fin.le_def.mpr (by
        change (q i).1 ≤ (q lastℓ).1 - z
        rw [hpq i, hpq lastℓ]
        have hp_lt : p i + 1 ≤ p lastℓ := hp_mono hilt
        have : p i * z + z ≤ p lastℓ * z := by nlinarith
        omega)
      have := (Matrix.isRowIncreasing_iff.mp hincℓ i).monotone hqi_le
      have := hx_dom i hilt
      omega
  · have hdecℓ : (P ℓ).IsRowDecreasing := (hallMono ℓ).resolve_left hincℓ
    let firstℓ : Fin (r ℓ) := ⟨0, by have := hr2 ℓ; omega⟩
    let lastℓ : Fin (r ℓ) := ⟨r ℓ - 1, by have := hr2 ℓ; omega⟩
    have hfl : firstℓ < lastℓ := Fin.lt_def.mpr (by change 0 < r ℓ - 1; have := hr2 ℓ; omega)
    rw [isDominationMonoClique_iff_strictMono]
    intro q hq hmem
    rw [dominationColor_eq_some_succ_iff]
    change h ℓ + 4 ≤ P ℓ firstℓ (q firstℓ) ∧
      ∀ i ≠ firstℓ, P ℓ i (q i) + 2 ≤ P ℓ firstℓ (q firstℓ)
    have hdivz : ∀ i : Fin (r ℓ), ∃ p : ℕ, 2 ≤ p ∧ p < N / z ∧ (q i).1 = p * z := fun i ↦ by
      rcases mem_image.mp (hmem i) with ⟨⟨p, hp⟩, -, hpq⟩
      exact ⟨p, (mem_Ico.mp hp).1, (mem_Ico.mp hp).2, congrArg Fin.val hpq.symm⟩
    choose p hp2 hpN hpq using hdivz
    have hp_mono : StrictMono p := fun a b hab ↦
      Nat.lt_of_mul_lt_mul_right (by rw [← hpq a, ← hpq b]; exact hq hab)
    have hq0z_ltN : (q firstℓ).1 + z < N := by
      have hp_lt : p firstℓ + 1 ≤ p lastℓ := hp_mono hfl
      have hql : (q lastℓ).1 < N := (q lastℓ).2
      rw [hpq firstℓ]; rw [hpq lastℓ] at hql; nlinarith
    let qnext : Fin N := ⟨(q firstℓ).1 + 1, by omega⟩
    let x : Fin N := ⟨(q firstℓ).1 + z, hq0z_ltN⟩
    let B := univ.filter fun y : Fin N ↦
      ∃ i' : Fin (r ℓ), firstℓ < i' ∧ P ℓ firstℓ qnext ≤ P ℓ i' y
    have hs_lt_x : (if hB : B.Nonempty then (B.max' hB).1 else 0) < x.1 := by
      have hgap := hDecBound ℓ qnext hdecℓ
      have hqnext_c : (qnext.1 : ℝ) = ((q firstℓ).1 : ℝ) + 1 := by push_cast [qnext]; ring
      have hx_c : (x.1 : ℝ) = ((q firstℓ).1 : ℝ) + (z : ℝ) := by push_cast [x]; ring
      have hlt : ((if hB : B.Nonempty then (B.max' hB).1 else 0 : ℕ) : ℝ) < (x.1 : ℝ) := by
        linarith
      exact_mod_cast hlt
    have hx_dom : ∀ i : Fin (r ℓ), firstℓ < i → P ℓ i x + 2 ≤ P ℓ firstℓ (q firstℓ) := by
      intro i hi
      have hstep1 : P ℓ i x < P ℓ firstℓ qnext := by
        by_contra hge; push Not at hge
        have hxB : x ∈ B := mem_filter.mpr ⟨mem_univ x, ⟨i, hi, hge⟩⟩
        have hBne : B.Nonempty := ⟨x, hxB⟩
        have hmax : x.1 ≤ (B.max' hBne).1 := le_max' B x hxB
        have hmax_lt : (B.max' hBne).1 < x.1 := by split_ifs at hs_lt_x; exact hs_lt_x
        omega
      have hstep2 : P ℓ firstℓ qnext < P ℓ firstℓ (q firstℓ) :=
        (Matrix.isRowDecreasing_iff.mp hdecℓ firstℓ) (Fin.lt_def.mpr (by
          change (q firstℓ).1 < (q firstℓ).1 + 1; omega))
      omega
    constructor
    · rcases hstar ℓ x with ⟨i, hi⟩
      by_cases hifirst : firstℓ < i
      · have := hx_dom i hifirst; omega
      · have hiEq : i = firstℓ := Fin.ext (by
          change i.1 = 0; have : ¬ 0 < i.1 := hifirst; omega)
        subst hiEq
        have hle : P ℓ firstℓ x ≤ P ℓ firstℓ (q firstℓ) :=
          (Matrix.isRowDecreasing_iff.mp hdecℓ firstℓ).antitone
            (Fin.le_def.mpr (by change (q firstℓ).1 ≤ (q firstℓ).1 + z; omega))
        omega
    · intro i hi
      have higt : firstℓ < i := Fin.lt_def.mpr (by
        change 0 < i.1; have hne : i.1 ≠ 0 := fun hEq ↦ hi (Fin.ext hEq); omega)
      have hx_le : x ≤ q i := Fin.le_def.mpr (by
        change (q firstℓ).1 + z ≤ (q i).1
        rw [hpq firstℓ, hpq i]
        have hp_lt : p firstℓ + 1 ≤ p i := hp_mono higt
        nlinarith)
      have := (Matrix.isRowDecreasing_iff.mp hdecℓ i).antitone hx_le
      have := hx_dom i higt
      omega

/-- The `(*)` case of the domination clique theorem: under the assumption that every column of
every `P i` has an entry at least `h i + 4`, there exists a common monochromatic clique of size
`(1 / 3^R) * N^(1 / (R - k + 1))` for all `N ≥ N₀(R)`. -/
private lemma exists_dominationMonoClique_of_star :
    ∀ R : ℕ, ∃ N₀ : ℕ, ∀ (k : ℕ), 1 ≤ k → ∀ (r : Fin k → ℕ), (∀ i, 1 ≤ r i) →
      ∑ i, r i = R → ∀ (N : ℕ), N₀ ≤ N →
      ∀ (P : ∀ i : Fin k, Matrix (Fin (r i)) (Fin N) ℤ) (h : Fin k → ℤ),
      (∀ i, (P i).IsRowMonotone) →
      (∀ i q, ∃ j, h i + 4 ≤ P i j q) →
      ∃ (C : Finset (Fin N)) (col : ∀ i, Fin (r i + 1)),
        (∀ i, IsDominationMonoClique (P i) (h i) C (col i)) ∧
        (1 / (3 : ℝ) ^ R) * (N : ℝ) ^ (1 / ((R - k + 1 : ℕ) : ℝ)) ≤ (C.card : ℝ) := by
  classical
  intro R
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    rcases Nat.lt_or_ge R 2 with hRlt | hR2
    · refine ⟨1, fun k hk r hr hR N hN P h hmono hstar ↦ ?_⟩
      have hkR : k ≤ R := by
        calc k = ∑ _ : Fin k, 1 := by simp
          _ ≤ ∑ i : Fin k, r i := sum_le_sum fun i _ ↦ hr i
          _ = R := hR
      have hR1 : R = 1 := by omega
      have hk1 : k = 1 := by omega
      subst hR1 hk1
      have hr0 : r 0 = 1 := by simpa using hR
      refine ⟨univ, fun i ↦ Fin.cast (by rw [Subsingleton.elim i 0, hr0]) (1 : Fin 2), ?_, ?_⟩
      · intro i
        have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0
        rw [← isDominationMonoClique_of_submatrix_cast hr0.symm,
          isDominationMonoClique_one_succ_iff]
        intro q _
        rcases hstar 0 q with ⟨j, hj⟩
        have hj0 : j = Fin.cast hr0.symm 0 := Fin.ext (by have := j.2; omega)
        simpa [Matrix.submatrix_apply, hj0] using hj
      · simp only [card_univ, Fintype.card_fin, Nat.sub_self, zero_add, Nat.cast_one, div_one,
          Real.rpow_one, pow_one]
        have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        linarith
    · let M : ℕ := (Finset.range R).attach.sup fun R' ↦ (ih R'.1 (mem_range.mp R'.2)).choose
      have hM : ∀ R' (hR' : R' < R), (ih R' hR').choose ≤ M := fun R' hR' ↦
        le_sup (f := fun x : {x // x ∈ Finset.range R} ↦ (ih x.1 (mem_range.mp x.2)).choose)
          (mem_attach _ ⟨R', mem_range.mpr hR'⟩)
      refine ⟨max (max (3 * M + 9) ((M + 2) ^ 2)) (9 ^ R),
        fun k hk r hr hR N hN P h hmono hstar ↦ ?_⟩
      have hN_3M : 3 * M + 9 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
      have hN_M2 : (M + 2) ^ 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
      have hN_9R : 9 ^ R ≤ N := le_trans (le_max_right _ _) hN
      have hN9 : 9 ≤ N := by omega
      -- Step 1: check if some `r ℓ = 1`.
      by_cases hex1 : ∃ ℓ : Fin k, r ℓ = 1
      · rcases hex1 with ⟨ℓ, hrℓ⟩
        have hk2 : 2 ≤ k := by
          by_contra hk1
          have hk1' : k = 1 := by omega
          subst hk1'
          have hℓ0 : ℓ = 0 := Subsingleton.elim ℓ 0
          subst hℓ0
          have : r 0 = R := by simpa using hR
          omega
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hk'1 : 1 ≤ k' := by omega
        let r' : Fin k' → ℕ := fun t ↦ r (ℓ.succAbove t)
        have hR'sum : ∑ t : Fin k', r' t = R - 1 := by
          have := Fin.sum_univ_succAbove r ℓ
          change ∑ i, r i = r ℓ + ∑ t, r' t at this
          omega
        have hNM : (ih (R - 1) (by omega)).choose ≤ N := by
          have := hM (R - 1) (by omega); omega
        rcases (ih (R - 1) (by omega)).choose_spec k' hk'1 r' (fun t ↦ hr (ℓ.succAbove t)) hR'sum N
            hNM (fun t ↦ P (ℓ.succAbove t)) (fun t ↦ h (ℓ.succAbove t))
            (fun t ↦ hmono (ℓ.succAbove t)) (fun t q ↦ hstar (ℓ.succAbove t) q) with
          ⟨C, col', hC', hcard'⟩
        have hlift : ∀ i : Fin (k' + 1), ∃ c : Fin (r i + 1),
            IsDominationMonoClique (P i) (h i) C c := by
          intro i
          by_cases hi : i = ℓ
          · rw [hi]
            refine ⟨Fin.cast (by omega) (1 : Fin 2), ?_⟩
            rw [← isDominationMonoClique_of_submatrix_cast hrℓ.symm,
              isDominationMonoClique_one_succ_iff]
            intro q _
            rcases hstar ℓ q with ⟨j, hj⟩
            have hj0 : j = Fin.cast hrℓ.symm 0 := Fin.ext (by have := j.2; omega)
            simpa [Matrix.submatrix_apply, hj0] using hj
          · rcases Fin.exists_succAbove_eq hi with ⟨t, rfl⟩
            exact ⟨col' t, hC' t⟩
        choose col hcol using hlift
        refine ⟨C, col, hcol, ?_⟩
        have hD : R - 1 - k' + 1 = R - (k' + 1) + 1 := by omega
        rw [hD] at hcard'
        have h3 : (1 / (3 : ℝ) ^ R) ≤ (1 / (3 : ℝ) ^ (R - 1)) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 3) (by omega : R - 1 ≤ R)
        exact le_trans (mul_le_mul_of_nonneg_right h3 (by positivity)) hcard'
      · push Not at hex1
        have hr2 : ∀ i : Fin k, 2 ≤ r i := fun i ↦ by have := hr i; have := hex1 i; omega
        have hkR : k < R := by
          have h2k : 2 * k ≤ R := by
            calc 2 * k = ∑ _ : Fin k, 2 := by simp [mul_comm]
              _ ≤ ∑ i : Fin k, r i := sum_le_sum fun i _ ↦ hr2 i
              _ = R := hR
          omega
        -- Step 2: check if some `P ℓ` is neither row-increasing nor row-decreasing.
        by_cases hmix : ∃ ℓ : Fin k, ¬ (P ℓ).IsRowIncreasing ∧ ¬ (P ℓ).IsRowDecreasing
        · rcases hmix with ⟨ℓ, hnotInc, hnotDec⟩
          rcases reduce_mixed_matrix r hr hR (by omega) P h hmono hstar ℓ hnotInc hnotDec with
            ⟨r', R', N', φ, P', hr'pos, hR'sum, hR'lt, hN'1, h3N', hmono', hstar', hlift⟩
          have hN'M : (ih R' hR'lt).choose ≤ N' := by have := hM R' hR'lt; omega
          rcases (ih R' hR'lt).choose_spec k hk r' hr'pos hR'sum N' hN'M P' h hmono' hstar' with
            ⟨C', col', hC', hcard'⟩
          rcases hlift C' col' hC' with ⟨col, hcol⟩
          refine ⟨C'.image φ, col, hcol, ?_⟩
          rw [card_image_of_injective _ φ.injective]
          have hR'k : k ≤ R' := by
            calc k = ∑ _ : Fin k, 1 := by simp
              _ ≤ ∑ i : Fin k, r' i := sum_le_sum fun i _ ↦ hr'pos i
              _ = R' := hR'sum
          have hpow : (1 / (3 : ℝ) ^ R) * (N : ℝ) ^ (1 / ((R - k + 1 : ℕ) : ℝ)) ≤
              (1 / (3 : ℝ) ^ (R' + 1)) * (N : ℝ) ^ (1 / ((R - k + 1 : ℕ) : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 3) (by omega : R' + 1 ≤ R)
          exact hpow.trans ((rpow_scale_div_three (by omega) (by omega) hN'1 h3N').trans hcard')
        · -- Step 3: every `P i` is either row-increasing or row-decreasing.
          push Not at hmix
          have hallMono : ∀ i : Fin k, (P i).IsRowIncreasing ∨ (P i).IsRowDecreasing := fun i ↦
            by_cases Or.inl (fun hnot ↦ Or.inr (hmix i hnot))
          set d : ℕ := R - k with hd_def
          have hd1 : 1 ≤ d := by omega
          set α : ℝ := (d : ℝ) / ((d + 1 : ℕ) : ℝ) with hα_def
          have hNalpha_M2 : ((M + 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ α := add_two_le_rpow_alpha hd1 hN_M2
          let sInc : (ℓ : Fin k) → Fin N → ℕ := fun ℓ q ↦
            let lastℓ : Fin (r ℓ) := ⟨r ℓ - 1, by have := hr2 ℓ; omega⟩
            let A := univ.filter fun s : Fin N ↦
              ∃ i : Fin (r ℓ), i < lastℓ ∧ P ℓ lastℓ q ≤ P ℓ i s
            if hA : A.Nonempty then (A.min' hA).1 else N - 1
          let sDec : (ℓ : Fin k) → Fin N → ℕ := fun ℓ q ↦
            let firstℓ : Fin (r ℓ) := ⟨0, by have := hr2 ℓ; omega⟩
            let B := univ.filter fun s : Fin N ↦
              ∃ i : Fin (r ℓ), firstℓ < i ∧ P ℓ firstℓ q ≤ P ℓ i s
            if hB : B.Nonempty then (B.max' hB).1 else 0
          -- Case 1: `∃ ℓ q`, `P ℓ` row-increasing with `q - sInc ℓ q > N^α`.
          by_cases hCase1 : ∃ (ℓ : Fin k) (q : Fin N),
              (P ℓ).IsRowIncreasing ∧ (N : ℝ) ^ α < (q.1 : ℝ) - (sInc ℓ q : ℝ)
          · rcases hCase1 with ⟨ℓ, q, hincℓ, hgap⟩
            have hsq_lt : sInc ℓ q + 2 ≤ q.1 := by
              have h2 : (2 : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ M + 2)
              by_contra hle
              have : (q.1 : ℝ) ≤ (sInc ℓ q : ℝ) + 1 := by
                exact_mod_cast (by omega : q.1 ≤ sInc ℓ q + 1)
              linarith
            let s : ℕ := sInc ℓ q
            have hs_ltN : s < N := by omega
            let lastℓ : Fin (r ℓ) := ⟨r ℓ - 1, by have := hr2 ℓ; omega⟩
            let A := univ.filter fun x : Fin N ↦
              ∃ i : Fin (r ℓ), i < lastℓ ∧ P ℓ lastℓ q ≤ P ℓ i x
            have hA_ne : A.Nonempty := by
              by_contra hemp
              have hsN : s = N - 1 := by
                dsimp only [s, sInc]
                split_ifs with hA'
                · exact absurd hA' hemp
                · rfl
              have := q.2; omega
            have hs_eq : s = (A.min' hA_ne).1 := by
              dsimp only [s, sInc]
              split_ifs with hA'
              · rfl
              · exact absurd hA_ne hA'
            rcases (mem_filter.mp (min'_mem A hA_ne)).2 with ⟨i₀, hi₀_lt, hi₀_ge⟩
            have hi₀_ge' : P ℓ lastℓ q ≤ P ℓ i₀ ⟨s, hs_ltN⟩ := by
              have hs_fin : (⟨s, hs_ltN⟩ : Fin N) = A.min' hA_ne := Fin.ext hs_eq
              rwa [hs_fin]
            let N' : ℕ := q.1 - s - 1
            have hN'_gt : (N : ℝ) ^ α - 1 < (N' : ℝ) := by
              have : (N' : ℝ) + (s : ℝ) + 1 = (q.1 : ℝ) := by
                exact_mod_cast (by omega : N' + s + 1 = q.1)
              linarith
            have hN'M : (ih (R - 1) (by omega)).choose ≤ N' := by
              have hMle := hM (R - 1) (by omega)
              have hcast : ((M + 2 : ℕ) : ℝ) = (M : ℝ) + 2 := by push_cast; ring
              by_contra hlt
              have : (N' : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : N' ≤ M)
              linarith
            let φ : Fin N' ↪o Fin N :=
              OrderEmbedding.ofStrictMono (fun u ↦ ⟨s + 2 + u.1, by omega⟩)
                (fun a b hab ↦ Fin.lt_def.mpr (by change s + 2 + a.1 < s + 2 + b.1; omega))
            let σ : Fin (r ℓ - 1) ↪o Fin (r ℓ) :=
              OrderEmbedding.ofStrictMono (fun u ↦ ⟨u.1, by have := hr2 ℓ; omega⟩)
                (fun _ _ hab ↦ hab)
            have hcrucial : ∀ u₁ u₂ : Fin N', P ℓ lastℓ (φ u₁) + 2 ≤ P ℓ i₀ (φ u₂) := by
              intro u₁ u₂
              have h1 := (Matrix.isRowIncreasing_iff.mp hincℓ lastℓ).monotone
                (a := φ u₁) (b := q)
                (Fin.le_def.mpr (by change s + 2 + u₁.1 ≤ q.1; omega))
              have h2 := strictMono_fin_int_add_le (Matrix.isRowIncreasing_iff.mp hincℓ i₀)
                (a := ⟨s, hs_ltN⟩) (b := ⟨s + 2, by omega⟩)
                (Fin.le_def.mpr (by change s ≤ s + 2; omega))
              have h3 := (Matrix.isRowIncreasing_iff.mp hincℓ i₀).monotone
                (a := ⟨s + 2, by omega⟩) (b := φ u₂)
                (Fin.le_def.mpr (by change s + 2 ≤ s + 2 + u₂.1; omega))
              simp only [Nat.add_sub_cancel_left] at h2
              omega
            have hℓinc : ((P ℓ).submatrix σ φ).IsRowIncreasing := by
              rw [Matrix.isRowIncreasing_iff]
              intro u x y hxy
              exact (Matrix.isRowIncreasing_iff.mp hincℓ (σ u)) (φ.strictMono hxy)
            have hℓstar : ∀ u : Fin N', ∃ v : Fin (r ℓ - 1), h ℓ + 4 ≤ P ℓ (σ v) (φ u) := by
              intro u
              rcases hstar ℓ (φ u) with ⟨j, hj⟩
              by_cases hjlast : j < lastℓ
              · exact ⟨⟨j.1, hjlast⟩, hj⟩
              · have hjEq : j = lastℓ := Fin.ext (by
                  change j.1 = r ℓ - 1; have := j.2; have : ¬ j.1 < r ℓ - 1 := hjlast; omega)
                subst hjEq
                have := hcrucial u u
                exact ⟨⟨i₀.1, hi₀_lt⟩, by change h ℓ + 4 ≤ P ℓ i₀ (φ u); omega⟩
            have hℓdom : ∀ q' : Fin (r ℓ) → Fin N', StrictMono q' →
                ∀ t : Fin (r ℓ), (∀ v : Fin (r ℓ - 1), σ v ≠ t) →
                  ∃ v : Fin (r ℓ - 1), P ℓ t (φ (q' t)) + 2 ≤ P ℓ (σ v) (φ (q' (σ v))) := by
              intro q' _ t ht
              have htlast : t = lastℓ := Fin.ext (by
                change t.1 = r ℓ - 1
                have := t.2; by_contra hne; exact ht ⟨t.1, by omega⟩ (Fin.ext rfl))
              subst htlast
              exact ⟨⟨i₀.1, hi₀_lt⟩, hcrucial (q' lastℓ) (q' i₀)⟩
            rcases reduce_update_row_submatrix r hr P h hmono hstar ℓ
                (by have := hr2 ℓ; omega) (by have := hr2 ℓ; omega) φ σ (Or.inl hℓinc)
                hℓstar hℓdom with ⟨r', P', hr'pos, hsum, hmono', hstar', hlift⟩
            have hR'sum : ∑ i, r' i = R - 1 := by have := hr2 ℓ; omega
            rcases (ih (R - 1) (by omega)).choose_spec k hk r' hr'pos hR'sum N' hN'M P' h
                hmono' hstar' with ⟨C', col', hC', hcard'⟩
            rcases hlift C' col' hC' with ⟨col, hcol⟩
            refine ⟨C'.image φ, col, hcol, ?_⟩
            rw [card_image_of_injective _ φ.injective]
            have hD1 : R - k + 1 = d + 1 := by omega
            have hD2 : R - 1 - k + 1 = d := by omega
            rw [hD1]; rw [hD2] at hcard'
            have hRstep : R = (R - 1) + 1 := by omega
            conv_lhs => rw [hRstep]
            exact (rpow_case12_bound hd1 hN9 hN'_gt).trans hcard'
          · -- Case 2: `∃ ℓ q`, `P ℓ` row-decreasing with `sDec ℓ q - q > N^α`.
            push Not at hCase1
            by_cases hCase2 : ∃ (ℓ : Fin k) (q : Fin N),
                (P ℓ).IsRowDecreasing ∧ (N : ℝ) ^ α < (sDec ℓ q : ℝ) - (q.1 : ℝ)
            · rcases hCase2 with ⟨ℓ, q, hdecℓ, hgap⟩
              have hqs_lt : q.1 + 2 ≤ sDec ℓ q := by
                have h2 : (2 : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ M + 2)
                by_contra hle
                have : (sDec ℓ q : ℝ) ≤ (q.1 : ℝ) + 1 := by
                  exact_mod_cast (by omega : sDec ℓ q ≤ q.1 + 1)
                linarith
              let s : ℕ := sDec ℓ q
              let firstℓ : Fin (r ℓ) := ⟨0, by have := hr2 ℓ; omega⟩
              let B := univ.filter fun x : Fin N ↦
                ∃ i : Fin (r ℓ), firstℓ < i ∧ P ℓ firstℓ q ≤ P ℓ i x
              have hB_ne : B.Nonempty := by
                by_contra hemp
                have hs0 : s = 0 := by
                  dsimp only [s, sDec]
                  split_ifs with hB'
                  · exact absurd hB' hemp
                  · rfl
                omega
              have hs_eq : s = (B.max' hB_ne).1 := by
                dsimp only [s, sDec]
                split_ifs with hB'
                · rfl
                · exact absurd hB_ne hB'
              have hs_ltN : s < N := by rw [hs_eq]; exact (B.max' hB_ne).2
              rcases (mem_filter.mp (max'_mem B hB_ne)).2 with ⟨i₀, hi₀_gt, hi₀_ge⟩
              have hi₀_ge' : P ℓ firstℓ q ≤ P ℓ i₀ ⟨s, hs_ltN⟩ := by
                have hs_fin : (⟨s, hs_ltN⟩ : Fin N) = B.max' hB_ne := Fin.ext hs_eq
                rwa [hs_fin]
              let N' : ℕ := s - q.1 - 1
              have hN'_gt : (N : ℝ) ^ α - 1 < (N' : ℝ) := by
                have : (N' : ℝ) + (q.1 : ℝ) + 1 = (s : ℝ) := by
                  exact_mod_cast (by omega : N' + q.1 + 1 = s)
                linarith
              have hN'M : (ih (R - 1) (by omega)).choose ≤ N' := by
                have hMle := hM (R - 1) (by omega)
                have hcast : ((M + 2 : ℕ) : ℝ) = (M : ℝ) + 2 := by push_cast; ring
                by_contra hlt
                have : (N' : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : N' ≤ M)
                linarith
              let φ : Fin N' ↪o Fin N :=
                OrderEmbedding.ofStrictMono (fun u ↦ ⟨q.1 + u.1, by omega⟩)
                  (fun a b hab ↦ Fin.lt_def.mpr (by change q.1 + a.1 < q.1 + b.1; omega))
              let σ : Fin (r ℓ - 1) ↪o Fin (r ℓ) :=
                OrderEmbedding.ofStrictMono (fun u ↦ ⟨u.1 + 1, by have := hr2 ℓ; omega⟩)
                  (fun a b hab ↦ Fin.lt_def.mpr
                    (by change a.1 + 1 < b.1 + 1; exact Nat.add_lt_add_right hab 1))
              have hcrucial : ∀ u₁ u₂ : Fin N', P ℓ firstℓ (φ u₁) + 2 ≤ P ℓ i₀ (φ u₂) := by
                intro u₁ u₂
                have h1 := (Matrix.isRowDecreasing_iff.mp hdecℓ firstℓ).antitone
                  (a := q) (b := φ u₁)
                  (Fin.le_def.mpr (by change q.1 ≤ q.1 + u₁.1; omega))
                have h2 := strictAnti_fin_int_add_le (Matrix.isRowDecreasing_iff.mp hdecℓ i₀)
                  (a := ⟨s - 2, by omega⟩) (b := ⟨s, hs_ltN⟩)
                  (Fin.le_def.mpr (by change s - 2 ≤ s; omega))
                have h3 := (Matrix.isRowDecreasing_iff.mp hdecℓ i₀).antitone
                  (a := φ u₂) (b := ⟨s - 2, by omega⟩)
                  (Fin.le_def.mpr (by change q.1 + u₂.1 ≤ s - 2; omega))
                have hsub : s - (s - 2) = 2 := by omega
                simp only [hsub] at h2
                omega
              have hℓdec : ((P ℓ).submatrix σ φ).IsRowDecreasing := by
                rw [Matrix.isRowDecreasing_iff]
                intro u x y hxy
                exact (Matrix.isRowDecreasing_iff.mp hdecℓ (σ u)) (φ.strictMono hxy)
              have hi₀_pos : 0 < i₀.1 := hi₀_gt
              have hσi₀ : σ ⟨i₀.1 - 1, by have := i₀.2; omega⟩ = i₀ :=
                Fin.ext (by change i₀.1 - 1 + 1 = i₀.1; omega)
              have hℓstar : ∀ u : Fin N', ∃ v : Fin (r ℓ - 1), h ℓ + 4 ≤ P ℓ (σ v) (φ u) := by
                intro u
                rcases hstar ℓ (φ u) with ⟨j, hj⟩
                by_cases hj0 : firstℓ < j
                · refine ⟨⟨j.1 - 1, by have := j.2; omega⟩, ?_⟩
                  have hσj : σ ⟨j.1 - 1, by have := j.2; omega⟩ = j :=
                    Fin.ext (by change j.1 - 1 + 1 = j.1; have : 0 < j.1 := hj0; omega)
                  rwa [hσj]
                · have hjEq : j = firstℓ := Fin.ext (by
                    change j.1 = 0; have : ¬ 0 < j.1 := hj0; omega)
                  subst hjEq
                  have := hcrucial u u
                  exact ⟨⟨i₀.1 - 1, by have := i₀.2; omega⟩, by rw [hσi₀]; omega⟩
              have hℓdom : ∀ q' : Fin (r ℓ) → Fin N', StrictMono q' →
                  ∀ t : Fin (r ℓ), (∀ v : Fin (r ℓ - 1), σ v ≠ t) →
                    ∃ v : Fin (r ℓ - 1), P ℓ t (φ (q' t)) + 2 ≤ P ℓ (σ v) (φ (q' (σ v))) := by
                intro q' _ t ht
                have ht0 : t = firstℓ := Fin.ext (by
                  change t.1 = 0
                  by_contra hne
                  exact ht ⟨t.1 - 1, by have := t.2; omega⟩
                    (Fin.ext (by change t.1 - 1 + 1 = t.1; omega)))
                subst ht0
                exact ⟨⟨i₀.1 - 1, by have := i₀.2; omega⟩, by rw [hσi₀]; exact hcrucial _ _⟩
              rcases reduce_update_row_submatrix r hr P h hmono hstar ℓ
                  (by have := hr2 ℓ; omega) (by have := hr2 ℓ; omega) φ σ (Or.inr hℓdec)
                  hℓstar hℓdom with ⟨r', P', hr'pos, hsum, hmono', hstar', hlift⟩
              have hR'sum : ∑ i, r' i = R - 1 := by have := hr2 ℓ; omega
              rcases (ih (R - 1) (by omega)).choose_spec k hk r' hr'pos hR'sum N' hN'M P' h
                  hmono' hstar' with ⟨C', col', hC', hcard'⟩
              rcases hlift C' col' hC' with ⟨col, hcol⟩
              refine ⟨C'.image φ, col, hcol, ?_⟩
              rw [card_image_of_injective _ φ.injective]
              have hD1 : R - k + 1 = d + 1 := by omega
              have hD2 : R - 1 - k + 1 = d := by omega
              rw [hD1]; rw [hD2] at hcard'
              have hRstep : R = (R - 1) + 1 := by omega
              conv_lhs => rw [hRstep]
              exact (rpow_case12_bound hd1 hN9 hN'_gt).trans hcard'
            · -- Case 3: periodic subset.
              push Not at hCase2
              exact case3_periodic_clique hk hR2 hkR r hr2 hN_9R P h hallMono hstar
                (fun ℓ q hinc ↦ hCase1 ℓ q hinc) (fun ℓ q hdec ↦ hCase2 ℓ q hdec)

/-- Removing `(*)` by induction on the upper bound `b` on the number of bad matrix indices. -/
private lemma exists_dominationMonoClique_of_bad_le :
    ∀ b R : ℕ, ∃ N₀ : ℕ, ∀ (k : ℕ), 1 ≤ k → ∀ (r : Fin k → ℕ), (∀ i, 1 ≤ r i) →
      ∑ i, r i = R → ∀ (N : ℕ), N₀ ≤ N →
      ∀ (P : ∀ i : Fin k, Matrix (Fin (r i)) (Fin N) ℤ) (h : Fin k → ℤ),
      (∀ i, (P i).IsRowMonotone) →
      (univ.filter fun i : Fin k ↦ ∃ q : Fin N, ∀ j : Fin (r i), P i j q < h i + 4).card ≤ b →
      ∃ (C : Finset (Fin N)) (col : ∀ i, Fin (r i + 1)),
        (∀ i, IsDominationMonoClique (P i) (h i) C (col i)) ∧
        (1 / (3 : ℝ) ^ (R + b)) * (N : ℝ) ^ (1 / ((R - k + 1 : ℕ) : ℝ)) ≤ (C.card : ℝ) := by
  classical
  intro b
  induction b with
  | zero =>
    intro R
    rcases exists_dominationMonoClique_of_star R with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun k hk r hr hR N hN P h hmono hbad ↦ ?_⟩
    have hstar : ∀ i q, ∃ j, h i + 4 ≤ P i j q := by
      intro i q
      by_contra hneg; push Not at hneg
      have hi : i ∈ univ.filter (fun i : Fin k ↦
          ∃ q : Fin N, ∀ j : Fin (r i), P i j q < h i + 4) :=
        mem_filter.mpr ⟨mem_univ i, ⟨q, hneg⟩⟩
      have hpos := card_pos.mpr ⟨i, hi⟩
      omega
    simpa [Nat.add_zero] using hN₀ k hk r hr hR N hN P h hmono hstar
  | succ b ih =>
    intro R
    let M : ℕ := (Finset.range (R + 1)).sup fun R' ↦ (ih R').choose
    have hM : ∀ R' ≤ R, (ih R').choose ≤ M := fun R' hR' ↦
      le_sup (f := fun R' ↦ (ih R').choose) (mem_range.mpr (by omega))
    refine ⟨max 36 (3 * M), fun k hk r hr hR N hN P h hmono hbad ↦ ?_⟩
    have hN36 : 36 ≤ N := le_trans (le_max_left _ _) hN
    have hN3M : 3 * M ≤ N := le_trans (le_max_right _ _) hN
    let Bad : Finset (Fin k) :=
      univ.filter fun i : Fin k ↦ ∃ q : Fin N, ∀ j : Fin (r i), P i j q < h i + 4
    have hBad_le : #Bad ≤ b + 1 := hbad
    by_cases hle_b : #Bad ≤ b
    · have hNM : (ih R).choose ≤ N := by have := hM R le_rfl; omega
      rcases (ih R).choose_spec k hk r hr hR N hNM P h hmono hle_b with ⟨C, col, hC, hcard⟩
      refine ⟨C, col, hC, ?_⟩
      have h3 : (1 / (3 : ℝ) ^ (R + (b + 1))) ≤ (1 / (3 : ℝ) ^ (R + b)) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 3) (by omega : R + b ≤ R + (b + 1))
      exact le_trans (mul_le_mul_of_nonneg_right h3 (by positivity)) hcard
    · rcases card_pos.mp (by omega : 0 < #Bad) with ⟨ℓ₀, hℓ₀_bad⟩
      let S : Finset (Fin N) := univ.filter fun q : Fin N ↦ ∀ j : Fin (r ℓ₀), P ℓ₀ j q < h ℓ₀ + 4
      by_cases hSbig : N ≤ 2 * #S
      · -- Subcase 1: `|S| ≥ N / 2`; delete first 3 and last 3 columns of `S`.
        let N'' : ℕ := #S - 6
        have h3N'' : N ≤ 3 * N'' := by omega
        have hN''1 : 1 ≤ N'' := by omega
        let φ : Fin N'' ↪o Fin N :=
          OrderEmbedding.ofStrictMono
            (fun u ↦ (S.orderEmbOfFin rfl) ⟨u.1 + 3, by omega⟩)
            (fun a b hab ↦ (S.orderEmbOfFin rfl).strictMono
              (Fin.lt_def.mpr (by change a.1 + 3 < b.1 + 3; exact Nat.add_lt_add_right hab 3)))
        have hPℓ₀_le : ∀ j : Fin (r ℓ₀), ∀ u : Fin N'', P ℓ₀ j (φ u) ≤ h ℓ₀ := by
          intro j u
          rcases Matrix.isRowMonotone_iff.mp (hmono ℓ₀) j with hinc | hdec
          · let f : Fin #S → ℤ := fun x ↦ P ℓ₀ j (S.orderEmbOfFin rfl x)
            have hf : StrictMono f := hinc.comp (S.orderEmbOfFin rfl).strictMono
            have hstep := strictMono_fin_int_add_le hf
              (a := ⟨u.1 + 3, by omega⟩) (b := ⟨u.1 + 6, by omega⟩)
              (Fin.le_def.mpr (by change u.1 + 3 ≤ u.1 + 6; omega))
            have hsub : u.1 + 6 - (u.1 + 3) = 3 := by omega
            have hlt := (mem_filter.mp (orderEmbOfFin_mem S rfl ⟨u.1 + 6, by omega⟩)).2 j
            simp only [f, hsub] at hstep
            change P ℓ₀ j (S.orderEmbOfFin rfl ⟨u.1 + 3, by omega⟩) ≤ h ℓ₀
            omega
          · let f : Fin #S → ℤ := fun x ↦ P ℓ₀ j (S.orderEmbOfFin rfl x)
            have hf : StrictAnti f := hdec.comp_strictMono (S.orderEmbOfFin rfl).strictMono
            have hstep := strictAnti_fin_int_add_le hf
              (a := ⟨u.1, by omega⟩) (b := ⟨u.1 + 3, by omega⟩)
              (Fin.le_def.mpr (by change u.1 ≤ u.1 + 3; omega))
            have hsub : u.1 + 3 - u.1 = 3 := by omega
            have hlt := (mem_filter.mp (orderEmbOfFin_mem S rfl ⟨u.1, by omega⟩)).2 j
            simp only [f, hsub] at hstep
            change P ℓ₀ j (S.orderEmbOfFin rfl ⟨u.1 + 3, by omega⟩) ≤ h ℓ₀
            omega
        by_cases hk1 : k = 1
        · subst hk1
          have hℓ₀0 : ℓ₀ = 0 := Subsingleton.elim ℓ₀ 0
          subst hℓ₀0
          refine ⟨univ.image φ, fun _ ↦ 0, ?_, ?_⟩
          · intro i
            rw [Subsingleton.elim i 0]
            exact (isDominationMonoClique_zero_of_forall_le
              (P := (P 0).submatrix id φ) (h := h 0) (C := univ)
              (fun j u _ ↦ hPℓ₀_le j u)).image_of_strictMono φ.strictMono
          · rw [card_image_of_injective _ φ.injective, card_univ, Fintype.card_fin]
            have hR1 : 1 ≤ R := by
              have : r 0 = R := by simpa using hR
              have := hr 0; omega
            have hD1 : R - 1 + 1 = R := by omega
            rw [hD1]
            have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
            have hNpow : (N : ℝ) ^ (1 / (R : ℝ)) ≤ (N : ℝ) := by
              calc (N : ℝ) ^ (1 / (R : ℝ)) ≤ (N : ℝ) ^ (1 : ℝ) := by
                    apply Real.rpow_le_rpow_of_exponent_le hN1
                    rw [div_le_one (by exact_mod_cast (by omega : 0 < R))]
                    exact_mod_cast hR1
                _ = (N : ℝ) := Real.rpow_one _
            have h3 : (1 / (3 : ℝ) ^ (R + (b + 1))) ≤ 1 / 3 := by
              apply one_div_le_one_div_of_le (by norm_num)
              exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 3) (by omega : 1 ≤ R + (b + 1))
            have hN''div : (N : ℝ) / 3 ≤ (N'' : ℝ) := by
              have : (N : ℝ) ≤ 3 * (N'' : ℝ) := by exact_mod_cast h3N''
              linarith
            calc (1 / (3 : ℝ) ^ (R + (b + 1))) * (N : ℝ) ^ (1 / (R : ℝ))
                ≤ (1 / 3 : ℝ) * (N : ℝ) := mul_le_mul h3 hNpow (by positivity) (by positivity)
              _ = (N : ℝ) / 3 := by ring
              _ ≤ (N'' : ℝ) := hN''div
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have hk'1 : 1 ≤ k' := by omega
          let r' : Fin k' → ℕ := fun t ↦ r (ℓ₀.succAbove t)
          let R' : ℕ := ∑ t : Fin k', r' t
          have hR'eq : R' + r ℓ₀ = R := by
            have := Fin.sum_univ_succAbove r ℓ₀
            change ∑ i, r i = r ℓ₀ + R' at this
            omega
          have hN''M : (ih R').choose ≤ N'' := by have := hM R' (by omega); omega
          let P'' : ∀ t : Fin k', Matrix (Fin (r' t)) (Fin N'') ℤ :=
            fun t ↦ (P (ℓ₀.succAbove t)).submatrix id φ
          let h'' : Fin k' → ℤ := fun t ↦ h (ℓ₀.succAbove t)
          let Bad'' : Finset (Fin k') :=
            univ.filter fun t : Fin k' ↦ ∃ u : Fin N'', ∀ j : Fin (r' t), P'' t j u < h'' t + 4
          have hBad''_le : #Bad'' ≤ b := by
            have himg : Bad''.image ℓ₀.succAbove ⊆ Bad.erase ℓ₀ := by
              intro i hi
              rcases mem_image.mp hi with ⟨t, ht, rfl⟩
              rw [mem_erase]
              rcases (mem_filter.mp ht).2 with ⟨u, hu⟩
              exact ⟨Fin.succAbove_ne ℓ₀ t, mem_filter.mpr ⟨mem_univ _, ⟨φ u, fun j ↦ hu j⟩⟩⟩
            have hcard_le : #Bad'' ≤ #(Bad.erase ℓ₀) := by
              calc #Bad'' = #(Bad''.image ℓ₀.succAbove) :=
                    (card_image_of_injective _ (Fin.succAbove_right_injective)).symm
                _ ≤ #(Bad.erase ℓ₀) := card_le_card himg
            rw [card_erase_of_mem hℓ₀_bad] at hcard_le
            omega
          rcases (ih R').choose_spec k' hk'1 r' (fun t ↦ hr (ℓ₀.succAbove t)) rfl N'' hN''M
              P'' h'' (fun t ↦ (hmono (ℓ₀.succAbove t)).submatrix_id_orderEmbedding φ)
              hBad''_le with ⟨C'', col'', hC'', hcard''⟩
          have hlift : ∀ i : Fin (k' + 1), ∃ c : Fin (r i + 1),
              IsDominationMonoClique (P i) (h i) (C''.image φ) c := by
            intro i
            by_cases hi : i = ℓ₀
            · rw [hi]
              exact ⟨0, (isDominationMonoClique_zero_of_forall_le
                (P := (P ℓ₀).submatrix id φ) (h := h ℓ₀) (C := C'')
                (fun j u _ ↦ hPℓ₀_le j u)).image_of_strictMono φ.strictMono⟩
            · rcases Fin.exists_succAbove_eq hi with ⟨t, rfl⟩
              exact ⟨col'' t, (hC'' t).image_of_strictMono φ.strictMono⟩
          choose col hcol using hlift
          refine ⟨C''.image φ, col, hcol, ?_⟩
          rw [card_image_of_injective _ φ.injective]
          have hR'k' : k' ≤ R' := by
            calc k' = ∑ _ : Fin k', 1 := by simp
              _ ≤ ∑ t : Fin k', r' t := sum_le_sum fun t _ ↦ hr (ℓ₀.succAbove t)
              _ = R' := rfl
          have hpow : (1 / (3 : ℝ) ^ (R + (b + 1))) *
                (N : ℝ) ^ (1 / ((R - (k' + 1) + 1 : ℕ) : ℝ)) ≤
              (1 / (3 : ℝ) ^ (R' + b + 1)) *
                (N : ℝ) ^ (1 / ((R - (k' + 1) + 1 : ℕ) : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 3)
              (by omega : R' + b + 1 ≤ R + (b + 1))
          have hDD : R' - k' + 1 ≤ R - (k' + 1) + 1 := by have := hr ℓ₀; omega
          exact hpow.trans ((rpow_scale_div_three (by omega) hDD hN''1 h3N'').trans hcard'')
      · -- Subcase 2: `|S| < N / 2`; restrict all matrices to columns `Sᶜ`.
        push Not at hSbig
        let Sc : Finset (Fin N) := univ \ S
        let N' : ℕ := #Sc
        have hN'eq : N' = N - #S := by simp [N', Sc, card_sdiff]
        have h3N' : N ≤ 3 * N' := by omega
        have hN'1 : 1 ≤ N' := by omega
        have hN'M : (ih R).choose ≤ N' := by have := hM R le_rfl; omega
        let φ : Fin N' ↪o Fin N := Sc.orderEmbOfFin rfl
        let P' : ∀ i : Fin k, Matrix (Fin (r i)) (Fin N') ℤ := fun i ↦ (P i).submatrix id φ
        let Bad' : Finset (Fin k) :=
          univ.filter fun i : Fin k ↦ ∃ u : Fin N', ∀ j : Fin (r i), P' i j u < h i + 4
        have hBad'_le : #Bad' ≤ b := by
          have hsub : Bad' ⊆ Bad.erase ℓ₀ := by
            intro i hi
            rw [mem_erase]
            rcases (mem_filter.mp hi).2 with ⟨u, hu⟩
            refine ⟨?_, mem_filter.mpr ⟨mem_univ i, ⟨φ u, fun j ↦ hu j⟩⟩⟩
            intro hiEq; subst hiEq
            exact (mem_sdiff.mp (orderEmbOfFin_mem Sc rfl u)).2
              (mem_filter.mpr ⟨mem_univ (φ u), fun j ↦ hu j⟩)
          have hcard_le := card_le_card hsub
          rw [card_erase_of_mem hℓ₀_bad] at hcard_le
          omega
        rcases (ih R).choose_spec k hk r hr hR N' hN'M P' h
            (fun i ↦ (hmono i).submatrix_id_orderEmbedding φ) hBad'_le with
          ⟨C', col, hC', hcard'⟩
        refine ⟨C'.image φ, col, fun i ↦ (hC' i).image_of_strictMono φ.strictMono, ?_⟩
        rw [card_image_of_injective _ φ.injective]
        have hRk : k ≤ R := by
          calc k = ∑ _ : Fin k, 1 := by simp
            _ ≤ ∑ i : Fin k, r i := sum_le_sum fun i _ ↦ hr i
            _ = R := hR
        have hpow : R + (b + 1) = (R + b) + 1 := by omega
        rw [hpow]
        exact (rpow_scale_div_three (by omega) le_rfl hN'1 h3N').trans hcard'

/-- For any `k ≥ 1` and any tuple of positive heights `r : Fin k → ℕ` with `R = ∑ i, r i`, there
exist `c > 0` and `N₀ : ℕ` such that for every `N ≥ N₀`, every `k`-tuple of row-monotone integer
matrices `P_i ∈ ℤ^{r_i × N}`, and every tuple of thresholds `h_i ∈ ℤ`, there exists a subset
`C ⊆ Fin N` of size at least `c * N^(1 / (R - k + 1))` that is a monochromatic clique in the
domination hypergraph of `(P_i, h_i)` for every `i : Fin k`. -/
theorem exists_dominationMonoClique_heterogeneous {k : ℕ} (hk : 1 ≤ k) (r : Fin k → ℕ)
    (hr : ∀ i, 1 ≤ r i) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ (P : ∀ i : Fin k, Matrix (Fin (r i)) (Fin N) ℤ) (h : Fin k → ℤ),
        (∀ i, (P i).IsRowMonotone) →
        ∃ (C : Finset (Fin N)) (col : ∀ i, Fin (r i + 1)),
          (∀ i, IsDominationMonoClique (P i) (h i) C (col i)) ∧
          c * (N : ℝ) ^ (1 / (((∑ i, r i) - k + 1 : ℕ) : ℝ)) ≤ (C.card : ℝ) := by
  let R : ℕ := ∑ i, r i
  rcases exists_dominationMonoClique_of_bad_le k R with ⟨N₀, hN₀⟩
  refine ⟨1 / (3 : ℝ) ^ (R + k), N₀, by positivity, fun N hN P h hmono ↦ ?_⟩
  have hbad : (univ.filter fun i : Fin k ↦
      ∃ q : Fin N, ∀ j : Fin (r i), P i j q < h i + 4).card ≤ k :=
    (card_filter_le _ _).trans_eq (card_fin k)
  exact hN₀ k hk r hr rfl N hN P h hmono hbad

/-- Uniform-height specialization: for any positive integers `r, k`, there exist `c > 0` and
`N₀ : ℕ` such that for every `N ≥ N₀`, every `k`-tuple of row-monotone matrices
`P_1, ..., P_k ∈ ℤ^{r × N}`, and every tuple of thresholds `h_1, ..., h_k ∈ ℤ`, there exists
`C ⊆ Fin N` of size at least `c * N^(1 / (r * k - k + 1))` that is a monochromatic clique in the
domination hypergraph of `(P_i, h_i)` for every `i : Fin k`. -/
theorem exists_dominationMonoClique {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ (P : Fin k → Matrix (Fin r) (Fin N) ℤ) (h : Fin k → ℤ),
        (∀ i, (P i).IsRowMonotone) →
        ∃ (C : Finset (Fin N)) (col : Fin k → Fin (r + 1)),
          (∀ i, IsDominationMonoClique (P i) (h i) C (col i)) ∧
          c * (N : ℝ) ^ (1 / ((r * k - k + 1 : ℕ) : ℝ)) ≤ (C.card : ℝ) := by
  rcases exists_dominationMonoClique_heterogeneous hk (fun _ : Fin k ↦ r) (fun _ ↦ hr) with
    ⟨c, N₀, hc, hN₀⟩
  refine ⟨c, N₀, hc, fun N hN P h hmono ↦ ?_⟩
  rcases hN₀ N hN P h hmono with ⟨C, col, hC, hcard⟩
  have hsum : (∑ _ : Fin k, r) = r * k := by simp [mul_comm]
  rw [hsum] at hcard
  exact ⟨C, col, hC, hcard⟩

end DominationLemma

end Papers.arxiv_2208_01010
