module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tayo Charles Adefokun, Opeoluwa Lawrence
   Ogundipe, Kingsley Nosa Onaiwu, and Deborah Olayide Ajayi, "Hamiltonian Complete Number of
   Some Variants of Caterpillar Graphs", arXiv:2209.04204, https://arxiv.org/abs/2209.04204.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties; https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04204.CaterpillarDecomposition
public import Papers.arxiv_2209_04204.LeafBoundAndStars

/-!
# Regular Caterpillars and Heavy Irregular Caterpillars

Proves the Section 3 regular caterpillar formulas (Theorems 3.1–3.3), Section 4's Lemma 4.1
lower bound for `(1, 2)`-leaf caterpillars (in generalized form for all `p i ≥ 1` and `n ≥ 2`),
and Theorem 4.1 for heavy caterpillars with `p i ≥ 3` (and more generally `p i ≥ 2`).

## Main declarations

- `Papers.arxiv_2209_04204.caterpillarLinearForestScore_le_two_mul`: universal bound
  `caterpillarLinearForestScore p s ≤ 2 * n`.
- `Papers.arxiv_2209_04204.hamiltonianCompleteNumber_caterpillarGraph_const_one`: **Theorem 3.1**,
  $\lambda_H(G_n) = \lceil n / 2 \rceil$ for the `1`-regular caterpillar (`2 ≤ n`).
- `Papers.arxiv_2209_04204.hamiltonianCompleteNumber_caterpillarGraph_ge_two`:
  $\lambda_H(\mathrm{Cat}(p)) = (\sum_i p_i) - n$ whenever `2 ≤ p i` for all `i` (`1 ≤ n`).
- `Papers.arxiv_2209_04204.hamiltonianCompleteNumber_caterpillarGraph_const_two`: **Theorem 3.2**,
  $\lambda_H(G_n) = n$ for the `2`-regular caterpillar (`1 ≤ n`).
- `Papers.arxiv_2209_04204.hamiltonianCompleteNumber_caterpillarGraph_const_ge_three`:
  **Theorem 3.3**, $\lambda_H(G_n(k)) = n(k - 1)$ for $k$-regular caterpillars with `3 ≤ k`
  (`1 ≤ n`).
- `Papers.arxiv_2209_04204.ceil_div_two_sum_le_hamiltonianCompleteNumber_caterpillarGraph`:
  **Lemma 4.1**, $\lceil (\sum_i p_i) / 2 \rceil \le \lambda_H(\mathrm{Cat}(p))$ for `2 ≤ n` and
  `∀ i, 1 ≤ p i` (subsuming `4 ≤ n` and `p i ∈ {1, 2}`).
- `Papers.arxiv_2209_04204.hamiltonianCompleteNumber_caterpillarGraph_ge_three`: **Theorem 4.1**,
  $\lambda_H(\mathrm{Cat}(p)) = (\sum_i p_i) - n$ for `1 ≤ n` and `∀ i, 3 ≤ p i`.

## Source correspondence

Corresponds to Section 3 (Theorems 3.1–3.3) and Section 4 (Remark 4.2, Lemma 4.1,
and Theorem 4.1) of `main.tex` (`arXiv:2209.04204v2`).
-/

public section

namespace Papers.arxiv_2209_04204

open SimpleGraph

/-- Universal upper bound for any caterpillar: every spine-edge selection `s` satisfies
`caterpillarLinearForestScore p s ≤ 2 * n`. -/
theorem caterpillarLinearForestScore_le_two_mul {n : ℕ} {p : Fin n → ℕ} (s : Fin n → Bool) :
    caterpillarLinearForestScore p s ≤ 2 * n := by
  have hmin : ∑ i : Fin n, min (p i) (2 - spineAdjCount s i) ≤
      ∑ i : Fin n, (2 - spineAdjCount s i) :=
    Finset.sum_le_sum fun i _ ↦ min_le_right _ _
  have hsum_add : (∑ i : Fin n, (2 - spineAdjCount s i)) + (∑ i : Fin n, spineAdjCount s i) =
      2 * n := by
    rw [← Finset.sum_add_distrib]
    have hconst : ∀ i : Fin n, (2 - spineAdjCount s i) + spineAdjCount s i = 2 := fun i ↦ by
      have := spineAdjCount_le_two s i; omega
    simp [hconst, mul_comm]
  rw [sum_spineAdjCount] at hsum_add
  rw [caterpillarLinearForestScore_def]
  omega

/-- **Theorem 3.1**: for the `1`-regular caterpillar `caterpillarGraph (fun _ : Fin n ↦ 1)` on
central path `P_n` (`2 ≤ n`, so `4 ≤ 2 * n`), its Hamiltonian complete number is `(n + 1) / 2`
(= `⌈n / 2⌉`). -/
theorem hamiltonianCompleteNumber_caterpillarGraph_const_one {n : ℕ} (hn : 2 ≤ n) :
    hamiltonianCompleteNumber (caterpillarGraph (fun _ : Fin n ↦ 1)) = (n + 1) / 2 := by
  let p : Fin n → ℕ := fun _ ↦ 1
  change hamiltonianCompleteNumber (caterpillarGraph p) = (n + 1) / 2
  have hcard : 3 ≤ Fintype.card (Fin n ⊕ (Σ i : Fin n, Fin (p i))) := by
    rw [card_caterpillarGraph_vertex]
    simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hnotH : ¬ (caterpillarGraph p).IsHamiltonian :=
    not_isHamiltonian_of_isAcyclic (isAcyclic_caterpillarGraph p) hcard
  have hleaves : (caterpillarGraph p).leafSet.ncard = n := by
    rw [ncard_leafSet_caterpillarGraph p (by omega) (fun h ↦ by omega)
      (fun _ ↦ ⟨le_rfl, le_rfl⟩)]
    simp [p]
  have hge : (n + 1) / 2 ≤ hamiltonianCompleteNumber (caterpillarGraph p) := by
    have := ceil_div_two_le_hamiltonianCompleteNumber (caterpillarGraph p) hcard
    rwa [hleaves] at this
  let s : Fin n → Bool := fun i ↦ decide (i.val % 2 = 0)
  have hscore : caterpillarLinearForestScore p s = n + n / 2 := by
    rw [caterpillarLinearForestScore_def]
    have hact : activeSpineEdges s = n / 2 := by
      rw [activeSpineEdges_def]
      have hfilt : (∑ i : Fin n, if i.val + 1 < n ∧ s i = true then 1 else 0) =
          (Finset.univ.filter (fun i : Fin n ↦ i.val + 1 < n ∧ i.val % 2 = 0)).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [s]
      rw [hfilt, ← Fintype.card_fin (n / 2), ← Finset.card_univ]
      symm
      refine Finset.card_bij (fun (k : Fin (n / 2)) _ ↦ (⟨2 * k.val, by omega⟩ : Fin n))
        (fun k _ ↦ by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
        (fun a _ b _ hEq ↦ Fin.ext (by
          have := congrArg Fin.val hEq; dsimp at this; omega))
        (fun i hi ↦ by
          rw [Finset.mem_filter] at hi
          refine ⟨⟨i.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    have hdeg_le1 : ∀ i : Fin n, spineAdjCount s i ≤ 1 := by
      intro i
      rw [spineAdjCount_def]
      by_cases h0 : 0 < i.val
      · by_cases hlt : i.val + 1 < n
        · by_cases hev : i.val % 2 = 0
          · have hprev : (i.val - 1) % 2 ≠ 0 := by omega
            simp [s, h0, hlt, hev, hprev]
          · have hprev : (i.val - 1) % 2 = 0 := by omega
            simp [s, h0, hlt, hev, hprev]
        · simp only [hlt, ↓reduceDIte, add_zero]
          split_ifs <;> omega
      · simp only [h0, ↓reduceDIte, zero_add]
        split_ifs <;> omega
    have hleaf_sum : ∑ i : Fin n, min (p i) (2 - spineAdjCount s i) = n := by
      have hterm : ∀ i : Fin n, min (p i) (2 - spineAdjCount s i) = 1 := fun i ↦ by
        have := hdeg_le1 i
        simp only [p]; omega
      simp [hterm]
    rw [hact, hleaf_sum, add_comm]
  have hle_max : n + n / 2 ≤ maxLinearForestEdges (caterpillarGraph p) :=
    hscore ▸ caterpillarLinearForestScore_le_maxLinearForestEdges p s
  have hdual := hamiltonianCompleteNumber_eq_card_sub_maxLinearForestEdges hcard hnotH
  rw [card_caterpillarGraph_vertex] at hdual
  have hsum : ∑ _i : Fin n, p _i = n := by simp [p]
  rw [hsum] at hdual
  omega

/-- Whenever every spine vertex `i : Fin n` (`1 ≤ n`) has `2 ≤ p i` attached leaves,
`hamiltonianCompleteNumber (caterpillarGraph p) = (∑ i : Fin n, p i) - n`. -/
theorem hamiltonianCompleteNumber_caterpillarGraph_ge_two {n : ℕ} (hn : 1 ≤ n)
    {p : Fin n → ℕ} (hp : ∀ i : Fin n, 2 ≤ p i) :
    hamiltonianCompleteNumber (caterpillarGraph p) = (∑ i : Fin n, p i) - n := by
  have hsum_ge : 2 * n ≤ ∑ i : Fin n, p i := by
    calc 2 * n = ∑ _i : Fin n, 2 := by simp [mul_comm]
      _ ≤ ∑ i : Fin n, p i := Finset.sum_le_sum fun i _ ↦ hp i
  have hcard : 3 ≤ Fintype.card (Fin n ⊕ (Σ i : Fin n, Fin (p i))) := by
    rw [card_caterpillarGraph_vertex]; omega
  have hnotH : ¬ (caterpillarGraph p).IsHamiltonian :=
    not_isHamiltonian_of_isAcyclic (isAcyclic_caterpillarGraph p) hcard
  have hmax_le : maxLinearForestEdges (caterpillarGraph p) ≤ 2 * n :=
    maxLinearForestEdges_caterpillarGraph_le p caterpillarLinearForestScore_le_two_mul
  have hmax_ge : 2 * n ≤ maxLinearForestEdges (caterpillarGraph p) := by
    have hscore : caterpillarLinearForestScore p (fun _ ↦ false) = 2 * n := by
      rw [caterpillarLinearForestScore_def, activeSpineEdges_def]
      have hact0 : (∑ i : Fin n, if i.val + 1 < n ∧ false = true then 1 else 0) = 0 := by simp
      have hcnt0 : ∀ i : Fin n, spineAdjCount (fun _ ↦ false) i = 0 := fun i ↦ by
        simp [spineAdjCount_def]
      have hleaf : ∑ i : Fin n, min (p i) (2 - spineAdjCount (fun _ ↦ false) i) = 2 * n := by
        have hterm : ∀ i : Fin n, min (p i) (2 - spineAdjCount (fun _ ↦ false) i) = 2 := fun i ↦ by
          rw [hcnt0 i]
          exact min_eq_right (hp i)
        simp [hterm, mul_comm]
      rw [hact0, zero_add, hleaf]
    exact hscore ▸ caterpillarLinearForestScore_le_maxLinearForestEdges p (fun _ ↦ false)
  have hmax_eq : maxLinearForestEdges (caterpillarGraph p) = 2 * n := le_antisymm hmax_le hmax_ge
  rw [hamiltonianCompleteNumber_eq_card_sub_maxLinearForestEdges hcard hnotH,
    card_caterpillarGraph_vertex, hmax_eq]
  omega

/-- **Theorem 3.2**: for the `2`-regular caterpillar `caterpillarGraph (fun _ : Fin n ↦ 2)` with
`1 ≤ n`, its Hamiltonian complete number is `n`. -/
theorem hamiltonianCompleteNumber_caterpillarGraph_const_two {n : ℕ} (hn : 1 ≤ n) :
    hamiltonianCompleteNumber (caterpillarGraph (fun _ : Fin n ↦ 2)) = n := by
  rw [hamiltonianCompleteNumber_caterpillarGraph_ge_two hn (fun _ ↦ le_rfl)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- **Theorem 3.3**: for the `k`-regular caterpillar `caterpillarGraph (fun _ : Fin n ↦ k)` with
`1 ≤ n` and `3 ≤ k`, its Hamiltonian complete number is `n * (k - 1)`. -/
theorem hamiltonianCompleteNumber_caterpillarGraph_const_ge_three {n k : ℕ} (hn : 1 ≤ n)
    (hk : 3 ≤ k) :
    hamiltonianCompleteNumber (caterpillarGraph (fun _ : Fin n ↦ k)) = n * (k - 1) := by
  rw [hamiltonianCompleteNumber_caterpillarGraph_ge_two hn (fun _ ↦ by omega)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Nat.mul_sub_left_distrib, mul_one]

/-- **Lemma 4.1** (generalized from `4 ≤ n` and `p i ∈ {1, 2}`): for any caterpillar
`caterpillarGraph p` with `2 ≤ n` and `1 ≤ p i` for every `i : Fin n`,
`((∑ i : Fin n, p i) + 1) / 2 ≤ hamiltonianCompleteNumber (caterpillarGraph p)`. -/
theorem ceil_div_two_sum_le_hamiltonianCompleteNumber_caterpillarGraph {n : ℕ} (hn : 2 ≤ n)
    {p : Fin n → ℕ} (hp : ∀ i : Fin n, 1 ≤ p i) :
    ((∑ i : Fin n, p i) + 1) / 2 ≤ hamiltonianCompleteNumber (caterpillarGraph p) := by
  have hsum_ge : n ≤ ∑ i : Fin n, p i := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, p i := Finset.sum_le_sum fun i _ ↦ hp i
  have hcard : 3 ≤ Fintype.card (Fin n ⊕ (Σ i : Fin n, Fin (p i))) := by
    rw [card_caterpillarGraph_vertex]; omega
  have hleaves : (caterpillarGraph p).leafSet.ncard = ∑ i : Fin n, p i :=
    ncard_leafSet_caterpillarGraph p (by omega) (fun h ↦ by omega)
      (fun _ ↦ ⟨hp _, hp _⟩)
  have h := ceil_div_two_le_hamiltonianCompleteNumber (caterpillarGraph p) hcard
  rwa [hleaves] at h

/-- **Theorem 4.1**: for any caterpillar `caterpillarGraph p` with `1 ≤ n` and `3 ≤ p i` for every
`i : Fin n`, `hamiltonianCompleteNumber (caterpillarGraph p) = (∑ i : Fin n, p i) - n`. -/
theorem hamiltonianCompleteNumber_caterpillarGraph_ge_three {n : ℕ} (hn : 1 ≤ n)
    {p : Fin n → ℕ} (hp : ∀ i : Fin n, 3 ≤ p i) :
    hamiltonianCompleteNumber (caterpillarGraph p) = (∑ i : Fin n, p i) - n :=
  hamiltonianCompleteNumber_caterpillarGraph_ge_two hn (fun i ↦ by have := hp i; omega)

end Papers.arxiv_2209_04204
