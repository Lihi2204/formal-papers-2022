module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang and Csaba Sándor,
"Additive completition of thin sets", arXiv:2209.08509 (v1), https://arxiv.org/abs/2209.08509.
Original paper copyright (c) 2022 Jin-Hui Fang, Csaba Sándor, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2209_08509.Defs
public import Papers.arxiv_2209_08509.LacunaryExcess
public import Papers.arxiv_2209_08509.RuzsaCovering

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Order.Basic

/-!
# Ruzsa's Modular-Covering Equivalence (Theorem B)

This module completes the proof of Ruzsa's modular-covering equivalence (Theorem B in Section 1)
of Jin-Hui Fang and Csaba Sándor, *"Additive completition of thin sets"* (`arXiv:2209.08509v1`),
inside `Papers.arxiv_2209_08509` under standard Lean axioms:

1. **Block-union exactness analysis**: geometric tail bound and adapted block-scale upper bound
   showing that Ruzsa's block union `Set.ruzsaBlockUnion M q U` built from minimal modular covers
   along a rapidly growing scale sequence `(M, q)` forms an exact additive complement in
   `Set.Ici 1` whenever `A(m_{i+1}) / A(m_i) → 1` and `A(m_i) * L(m_i) / m_i → 1`.
2. **Three-way equivalence (`List.TFAE`)**: mutual equivalence of admitting an exact additive
   complement `B ⊆ Set.Ici 1`, full modular-covering asymptotics
   `(A.natCount m * A.modCoverNum m : ℝ) / m → 1`, and subsequential modular-covering asymptotics
   under the doubling regularity assumption `(A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ) → 1`.

## Main declarations

- `ruzsa_theoremB_a_iff_b`: equivalence between existence of a positive-integer exact additive
  complement and full modular-covering asymptotics under `A(2x) / A(x) → 1`.
- `ruzsa_theoremB_b_iff_c`: equivalence between full and subsequential modular-covering
  asymptotics under `A(2x) / A(x) → 1`.
- `ruzsa_theoremB_tfae`: `List.TFAE` formulation combining all three conditions in Theorem B.
-/

public section

open scoped Finset

namespace Papers.arxiv_2209_08509

section TheoremB

private lemma geometric_tail_bound {A : Set ℕ} {M q : ℕ → ℕ} {U : ℕ → Finset ℕ}
    (hM_pos : ∀ k, 1 ≤ M k) (hq8 : ∀ k, 8 ≤ q k) (hgrow : ∀ k, q k * M k ≤ M (k + 1))
    (hAk_pos : ∀ k, 1 ≤ A.natCount (M k))
    (hM_le2 : ∀ k, (A.natCount (M (k + 1)) : ℝ) ≤ 2 * (A.natCount (M k) : ℝ))
    (hU_le2 : ∀ k, (A.natCount (M k) * #(U k) : ℝ) / (M k : ℝ) ≤ 2) (k : ℕ) :
    ((∑ j ∈ Finset.range (k - 1),
      ((q (j + 1) * M (j + 1)) / M j - q j + 2) * #(U j) : ℕ) : ℝ) ≤
      12 * ((M k : ℝ) / (A.natCount (M k) : ℝ)) := by
  let w : ℕ → ℝ := fun s ↦ (M s : ℝ) / (A.natCount (M s) : ℝ)
  have hw_nonneg : ∀ s, 0 ≤ w s := fun s ↦ by dsimp only [w]; positivity
  have hw_step : ∀ s, 4 * w s ≤ w (s + 1) := fun s ↦ by
    dsimp only [w]
    have hAs : (0 : ℝ) < (A.natCount (M s) : ℝ) := by exact_mod_cast hAk_pos s
    have hAs1 : (0 : ℝ) < (A.natCount (M (s + 1)) : ℝ) := by exact_mod_cast hAk_pos (s + 1)
    have hM8 : 8 * (M s : ℝ) ≤ (M (s + 1) : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right (M s) (hq8 s)).trans (hgrow s)
    rw [← mul_div_assoc, div_le_div_iff₀ hAs hAs1]
    nlinarith [hM_le2 s]
  have hw_sum : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), w i ≤ (4 / 3 : ℝ) * w n := fun n ↦ by
    induction n with
    | zero =>
      rw [Finset.range_one, Finset.sum_singleton]
      linarith [hw_nonneg 0]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [hw_step n]
  have hterm : ∀ j ∈ Finset.range (k - 1),
      ((((q (j + 1) * M (j + 1)) / M j - q j + 2) * #(U j) : ℕ) : ℝ) ≤ 9 * w (j + 2) :=
    fun j _ ↦ by
      have hMj : (0 : ℝ) < (M j : ℝ) := by exact_mod_cast hM_pos j
      have hAj : (0 : ℝ) < (A.natCount (M j) : ℝ) := by exact_mod_cast hAk_pos j
      have hAj2 : (0 : ℝ) < (A.natCount (M (j + 2)) : ℝ) := by exact_mod_cast hAk_pos (j + 2)
      have hUj_le : (#(U j) : ℝ) ≤ 2 * w j := by
        have h1 := (div_le_iff₀ hMj).mp (hU_le2 j)
        dsimp only [w]
        rw [← mul_div_assoc]
        exact (le_div_iff₀ hAj).mpr (by linarith)
      have hdiv_le : ((((q (j + 1) * M (j + 1)) / M j - q j + 2) : ℕ) : ℝ) ≤
          (M (j + 2) : ℝ) / (M j : ℝ) + 2 := by
        have hsub : (q (j + 1) * M (j + 1)) / M j - q j + 2 ≤
            (q (j + 1) * M (j + 1)) / M j + 2 := Nat.add_le_add_right (Nat.sub_le _ _) 2
        have hmul : ((q (j + 1) * M (j + 1)) / M j) * M j ≤ M (j + 2) :=
          (Nat.div_mul_le_self _ _).trans (hgrow (j + 1))
        have hcast : (((q (j + 1) * M (j + 1)) / M j : ℕ) : ℝ) ≤
            (M (j + 2) : ℝ) / (M j : ℝ) := (le_div_iff₀ hMj).mpr (by exact_mod_cast hmul)
        exact (Nat.cast_le.mpr hsub).trans (by push_cast; linarith)
      have hA_j2 : (A.natCount (M (j + 2)) : ℝ) ≤ 4 * (A.natCount (M j) : ℝ) := by
        linarith [hM_le2 (j + 1), hM_le2 j]
      have hfrac : 2 * ((M (j + 2) : ℝ) / (A.natCount (M j) : ℝ)) ≤ 8 * w (j + 2) := by
        dsimp only [w]
        rw [show 2 * ((M (j + 2) : ℝ) / (A.natCount (M j) : ℝ)) =
            (2 * (M (j + 2) : ℝ)) / (A.natCount (M j) : ℝ) by ring,
          show 8 * ((M (j + 2) : ℝ) / (A.natCount (M (j + 2)) : ℝ)) =
            (8 * (M (j + 2) : ℝ)) / (A.natCount (M (j + 2)) : ℝ) by ring,
          div_le_div_iff₀ hAj hAj2]
        nlinarith [Nat.cast_nonneg (α := ℝ) (M (j + 2))]
      have hw_le : 4 * w j ≤ w (j + 2) := by
        linarith [hw_step j, hw_step (j + 1), hw_nonneg (j + 1)]
      rw [Nat.cast_mul]
      calc ((((q (j + 1) * M (j + 1)) / M j - q j + 2) : ℕ) : ℝ) * (#(U j) : ℝ)
          ≤ ((M (j + 2) : ℝ) / (M j : ℝ) + 2) * (2 * w j) :=
            mul_le_mul hdiv_le hUj_le (by positivity) (by positivity)
        _ = 2 * ((M (j + 2) : ℝ) / (A.natCount (M j) : ℝ)) + 4 * w j := by
            dsimp only [w]; field_simp; ring
        _ ≤ 9 * w (j + 2) := by linarith
  rw [Nat.cast_sum]
  calc ∑ j ∈ Finset.range (k - 1),
        ((((q (j + 1) * M (j + 1)) / M j - q j + 2) * #(U j) : ℕ) : ℝ)
      ≤ ∑ j ∈ Finset.range (k - 1), 9 * w (j + 2) := Finset.sum_le_sum hterm
    _ = 9 * ∑ j ∈ Finset.range (k - 1), w (j + 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ 9 * ∑ i ∈ Finset.range (k + 1), w i := mul_le_mul_of_nonneg_left (by
        have hinj : Set.InjOn (fun j : ℕ ↦ j + 2) (Finset.range (k - 1) : Set ℕ) :=
          fun _ _ _ _ h ↦ by dsimp only at h; omega
        rw [← Finset.sum_image (f := w) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
          rw [Finset.mem_range] at hj ⊢
          omega) (fun i _ _ ↦ hw_nonneg i)) (by positivity)
    _ ≤ 12 * w k := by linarith [hw_sum k]

private lemma adapted_pointwise_main_bound {A : Set ℕ} {M q : ℕ → ℕ} {U : ℕ → Finset ℕ}
    (hM_pos : ∀ k, 1 ≤ M k) (hq8 : ∀ k, 8 ≤ q k) (hgrow : ∀ k, q k * M k ≤ M (k + 1))
    (hU : ∀ k, U k ⊆ Finset.Icc 1 (M k)) (hAk_pos : ∀ k, 1 ≤ A.natCount (M k))
    (hM_le2 : ∀ k, (A.natCount (M (k + 1)) : ℝ) ≤ 2 * (A.natCount (M k) : ℝ))
    (hU_le2 : ∀ k, (A.natCount (M k) * #(U k) : ℝ) / (M k : ℝ) ≤ 2)
    {k : ℕ} (hk1 : 1 ≤ k) {x : ℝ}
    (hx_lo : ((q k * M k : ℕ) : ℝ) ≤ x)
    (hx_hi : x ≤ (((q (k + 1) - 1 : ℕ) * M (k + 1) : ℕ) : ℝ)) :
    let α : ℕ → ℝ := fun j ↦ (A.natCount (M j) * #(U j) : ℝ) / (M j : ℝ)
    (A.realCount x * (Set.ruzsaBlockUnion M q U).realCount x : ℝ) / x ≤
      ((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M k) : ℝ)) * α k +
      2 * ((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M k) : ℝ)) * α k * ((1 : ℝ) / (q k : ℝ)) +
      max 0 (((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M (k - 1)) : ℝ)) * α (k - 1) -
        ((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M k) : ℝ)) * α k) +
      12 * ((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M k) : ℝ)) * ((1 : ℝ) / (q k : ℝ)) := by
  dsimp only
  let α : ℕ → ℝ := fun j ↦ (A.natCount (M j) * #(U j) : ℝ) / (M j : ℝ)
  have hq2 : ∀ j, 2 ≤ q j := fun j ↦ by have := hq8 j; omega
  have hMk_pos : (0 : ℝ) < (M k : ℝ) := by exact_mod_cast hM_pos k
  have hMkm1_pos : (0 : ℝ) < (M (k - 1) : ℝ) := by exact_mod_cast hM_pos (k - 1)
  have hqk_pos : (0 : ℝ) < (q k : ℝ) := by exact_mod_cast (by have := hq8 k; omega : 0 < q k)
  have hAk_rpos : (0 : ℝ) < (A.natCount (M k) : ℝ) := by exact_mod_cast hAk_pos k
  have hAkm1_rpos : (0 : ℝ) < (A.natCount (M (k - 1)) : ℝ) := by exact_mod_cast hAk_pos (k - 1)
  have hx_pos : 0 < x := lt_of_lt_of_le (by push_cast; positivity) hx_lo
  have hBx_nat := Set.ruzsaBlockUnion_realCount_le hM_pos hq2 hgrow hU hx_lo hx_hi
  have hsum_split : ∑ j ∈ Finset.range k, ((q (j + 1) * M (j + 1)) / M j - q j + 2) * #(U j) =
      (∑ j ∈ Finset.range (k - 1), ((q (j + 1) * M (j + 1)) / M j - q j + 2) * #(U j)) +
        ((q k * M k) / M (k - 1) - q (k - 1) + 2) * #(U (k - 1)) := by
    nth_rw 1 [show k = (k - 1) + 1 by omega]
    rw [Finset.sum_range_succ, Nat.sub_add_cancel hk1]
  rw [hsum_split] at hBx_nat
  have htail := geometric_tail_bound hM_pos hq8 hgrow hAk_pos hM_le2 hU_le2 k
  have hkm1 : ((((q k * M k) / M (k - 1) - q (k - 1) + 2) * #(U (k - 1)) : ℕ) : ℝ) ≤
      ((q k : ℝ) * (M k : ℝ) / (M (k - 1) : ℝ)) * (#(U (k - 1)) : ℝ) := by
    have hdiv_ge : q (k - 1) ≤ (q k * M k) / M (k - 1) :=
      (Nat.le_div_iff_mul_le (hM_pos (k - 1))).mpr (by
        have h1 : q (k - 1) * M (k - 1) ≤ M k := by
          have := hgrow (k - 1); rwa [Nat.sub_add_cancel hk1] at this
        nlinarith [hq2 k])
    have hqkm1 := hq2 (k - 1)
    have hsub : (q k * M k) / M (k - 1) - q (k - 1) + 2 ≤ (q k * M k) / M (k - 1) := by omega
    have h2 : ((((q k * M k) / M (k - 1) - q (k - 1) + 2) * #(U (k - 1)) : ℕ) : ℝ) ≤
        (((q k * M k) / M (k - 1) : ℕ) : ℝ) * (#(U (k - 1)) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right #(U (k - 1)) hsub
    exact h2.trans (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ hMkm1_pos).mpr (by exact_mod_cast Nat.div_mul_le_self (q k * M k) (M (k - 1))))
      (Nat.cast_nonneg _))
  have hblk : (((⌊x / (M k : ℝ)⌋₊ - q k + 2) * #(U k) : ℕ) : ℝ) ≤
      (x / (M k : ℝ) - (q k : ℝ) + 2) * (#(U k) : ℝ) := by
    have hfl_ge : q k ≤ ⌊x / (M k : ℝ)⌋₊ :=
      Nat.le_floor ((le_div_iff₀ hMk_pos).mpr (by simpa only [Nat.cast_mul] using hx_lo))
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hfl_ge]
    push_cast
    exact mul_le_mul_of_nonneg_right
      (by linarith [Nat.floor_le (div_nonneg hx_pos.le hMk_pos.le)]) (Nat.cast_nonneg _)
  have hBx_real : ((Set.ruzsaBlockUnion M q U).realCount x : ℝ) ≤
      (x / (M k : ℝ)) * (#(U k) : ℝ) + 2 * (#(U k) : ℝ) +
      (q k : ℝ) * (M k : ℝ) *
        ((#(U (k - 1)) : ℝ) / (M (k - 1) : ℝ) - (#(U k) : ℝ) / (M k : ℝ)) +
      12 * ((M k : ℝ) / (A.natCount (M k) : ℝ)) := by
    have h1 : ((Set.ruzsaBlockUnion M q U).realCount x : ℝ) ≤ _ := Nat.cast_le.mpr hBx_nat
    rw [Nat.cast_add, Nat.cast_add] at h1
    have halg : (x / (M k : ℝ) - (q k : ℝ) + 2) * (#(U k) : ℝ) +
        ((q k : ℝ) * (M k : ℝ) / (M (k - 1) : ℝ)) * (#(U (k - 1)) : ℝ) =
        (x / (M k : ℝ)) * (#(U k) : ℝ) + 2 * (#(U k) : ℝ) +
        (q k : ℝ) * (M k : ℝ) *
          ((#(U (k - 1)) : ℝ) / (M (k - 1) : ℝ) - (#(U k) : ℝ) / (M k : ℝ)) := by
      field_simp; ring
    linarith
  have hAx_le : (A.realCount x : ℝ) ≤ (A.natCount (M (k + 2)) : ℝ) := by
    rw [← A.realCount_natCast]
    have hx_le_M : x ≤ (M (k + 2) : ℝ) := hx_hi.trans <| by
      exact_mod_cast (Nat.mul_le_mul_right (M (k + 1)) (Nat.sub_le _ 1)).trans (hgrow (k + 1))
    exact_mod_cast A.realCount_mono hx_le_M
  have hAx_div : ∀ y : ℝ, 0 ≤ y → (A.realCount x : ℝ) / x * y ≤
      (A.natCount (M (k + 2)) : ℝ) * y / ((q k : ℝ) * (M k : ℝ)) := fun y hy ↦ by
    rw [show (A.realCount x : ℝ) / x * y = (A.realCount x : ℝ) * y / x by ring]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hAx_le hy)
      (by positivity) (by simpa only [Nat.cast_mul] using hx_lo)
  have hT1 : (A.realCount x : ℝ) / x * ((x / (M k : ℝ)) * (#(U k) : ℝ)) ≤
      ((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M k) : ℝ)) * α k := by
    rw [show (A.realCount x : ℝ) / x * ((x / (M k : ℝ)) * (#(U k) : ℝ)) =
        (A.realCount x : ℝ) * (#(U k) : ℝ) / (M k : ℝ) by field_simp,
      show ((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M k) : ℝ)) * α k =
        (A.natCount (M (k + 2)) : ℝ) * (#(U k) : ℝ) / (M k : ℝ) by dsimp only [α]; field_simp]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAx_le (Nat.cast_nonneg _)) hMk_pos.le
  have hT2 : (A.realCount x : ℝ) / x * (2 * (#(U k) : ℝ)) ≤
      2 * ((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M k) : ℝ)) * α k * ((1 : ℝ) / (q k : ℝ)) :=
    (hAx_div _ (by positivity)).trans_eq (by dsimp only [α]; field_simp)
  have hT3 : (A.realCount x : ℝ) / x * ((q k : ℝ) * (M k : ℝ) *
      ((#(U (k - 1)) : ℝ) / (M (k - 1) : ℝ) - (#(U k) : ℝ) / (M k : ℝ))) ≤
      max 0 (((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M (k - 1)) : ℝ)) * α (k - 1) -
        ((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M k) : ℝ)) * α k) := by
    set diff := (#(U (k - 1)) : ℝ) / (M (k - 1) : ℝ) - (#(U k) : ℝ) / (M k : ℝ)
    by_cases hdiff : diff ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiff)).trans (le_max_left _ _)
    · push Not at hdiff
      refine (hAx_div _ (by positivity)).trans <| (le_of_eq ?_).trans (le_max_right _ _)
      dsimp only [diff, α]; field_simp
  have hT4 : (A.realCount x : ℝ) / x * (12 * ((M k : ℝ) / (A.natCount (M k) : ℝ))) ≤
      12 * ((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M k) : ℝ)) * ((1 : ℝ) / (q k : ℝ)) :=
    (hAx_div _ (by positivity)).trans_eq (by field_simp)
  have hmul := mul_le_mul_of_nonneg_left hBx_real (by positivity : 0 ≤ (A.realCount x : ℝ) / x)
  rw [show (A.realCount x * (Set.ruzsaBlockUnion M q U).realCount x : ℝ) / x =
      (A.realCount x : ℝ) / x * ((Set.ruzsaBlockUnion M q U).realCount x : ℝ) by ring]
  rw [mul_add, mul_add, mul_add] at hmul
  linarith

private lemma eventually_lt_realCount_mul_div {A B : Set ℕ} (hAB : A.IsAdditiveComplement B)
    {c : ℝ} (hc : c < 1) :
    ∀ᶠ x : ℝ in Filter.atTop, c < (A.realCount x * B.realCount x : ℝ) / x := by
  obtain ⟨N₀, hN₀⟩ := hAB.exists_natCount_mul_ge
  set δ : ℝ := 1 - c
  refine Filter.eventually_atTop.mpr ⟨max ((N₀ : ℝ) + 2) (((N₀ : ℝ) + 1) / δ + 1), fun x hx ↦ ?_⟩
  have hxN : (N₀ : ℝ) + 2 ≤ x := (le_max_left _ _).trans hx
  have hxδ : ((N₀ : ℝ) + 1) / δ + 1 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) N₀]
  have hfl_ge : N₀ + 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hcast : ((⌊x⌋₊ + 1 - N₀ : ℕ) : ℝ) ≤ (A.natCount ⌊x⌋₊ * B.natCount ⌊x⌋₊ : ℝ) := by
    exact_mod_cast hN₀ ⌊x⌋₊ (by omega)
  rw [Nat.cast_sub (by omega : N₀ ≤ ⌊x⌋₊ + 1)] at hcast
  push_cast at hcast
  rw [A.realCount_eq_natCount_floor hx_pos.le, B.realCount_eq_natCount_floor hx_pos.le]
  have hmul := (div_lt_iff₀ (sub_pos.mpr hc)).mp (by linarith : ((N₀ : ℝ) + 1) / δ < x)
  exact (lt_div_iff₀ hx_pos).mpr (by linarith [Nat.sub_one_lt_floor x])

private lemma ruzsa_theoremB_c_imp_a {A : Set ℕ} (hA_inf : A.Infinite)
    (hdoub : Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1))
    {m : ℕ → ℕ} (hm_pos : ∀ i, 1 ≤ m i) (hm_mono : StrictMono m)
    (hA_step : Filter.Tendsto (fun i : ℕ ↦ (A.natCount (m (i + 1)) : ℝ) / (A.natCount (m i) : ℝ))
      Filter.atTop (nhds 1))
    (hL_lim : Filter.Tendsto
      (fun i : ℕ ↦ (A.natCount (m i) * A.modCoverNum (m i) : ℝ) / (m i : ℝ))
      Filter.atTop (nhds 1)) :
    ∃ B : Set ℕ, B ⊆ Set.Ici 1 ∧ A.IsExactAdditiveComplement B := by
  classical
  obtain ⟨M, q, hM_pos, hq8, hgrow, hAk_pos, hM_le2, hLk_le2, hq_top, hM_ratio, hM_L⟩ :=
    exists_adapted_block_seq hA_inf hdoub hm_pos hm_mono hA_step hL_lim
  have hM_ne : ∀ k, (A ∩ Set.Iic (M k)).Nonempty := fun k ↦ by
    have hk := hAk_pos k
    rw [A.natCount_def] at hk
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  choose U hU_sub hU_card hU_cov using fun k ↦ Set.exists_finset_Icc_modCover (hM_pos k) (hM_ne k)
  let B : Set ℕ := Set.ruzsaBlockUnion M q U
  have hB_pos : B ⊆ Set.Ici 1 := fun _ hb ↦ Set.pos_of_mem_ruzsaBlockUnion hU_sub hb
  have hM_mono : StrictMono M := strictMono_nat_of_lt_succ fun k ↦ by
    nlinarith [hM_pos k, hq8 k, hgrow k]
  have hqM_unb : ∀ N : ℕ, ∃ k, N < q k * M k := fun N ↦ by
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
      (hM_mono.tendsto_atTop (Filter.Ici_mem_atTop (N + 1)))
    have hMk : N + 1 ≤ M k := hk k le_rfl
    exact ⟨k, by nlinarith [hq8 k]⟩
  have hAB_comp : A.IsAdditiveComplement B :=
    Set.isAdditiveComplement_ruzsaBlockUnion hM_pos (fun k ↦ by have := hq8 k; omega)
      hqM_unb hU_sub hU_cov
  refine ⟨B, hB_pos, Set.isExactAdditiveComplement_iff.mpr ⟨hAB_comp,
    tendsto_order.mpr ⟨fun c hc ↦ eventually_lt_realCount_mul_div hAB_comp hc, fun c hc ↦ ?_⟩⟩⟩
  let α : ℕ → ℝ := fun k ↦ (A.natCount (M k) * #(U k) : ℝ) / (M k : ℝ)
  have hα_lim : Filter.Tendsto α Filter.atTop (nhds 1) := by
    refine hM_L.congr fun k ↦ ?_
    simp only [α, hU_card k]
  have hU_le2 : ∀ k, α k ≤ 2 := fun k ↦ by simpa only [α, hU_card k] using hLk_le2 k
  have hstep_d : ∀ d : ℕ,
      Filter.Tendsto (fun k ↦ (A.natCount (M (k + d)) : ℝ) / (A.natCount (M k) : ℝ))
        Filter.atTop (nhds 1) →
      Filter.Tendsto (fun k ↦ (A.natCount (M (k + (d + 1))) : ℝ) / (A.natCount (M k) : ℝ))
        Filter.atTop (nhds 1) := fun d hd ↦ by
    have hprod := (hd.comp (Filter.tendsto_add_atTop_nat 1)).mul hM_ratio
    rw [mul_one] at hprod
    refine hprod.congr fun k ↦ ?_
    have hne : (A.natCount (M (k + 1)) : ℝ) ≠ 0 := by
      exact_mod_cast (by have := hAk_pos (k + 1); omega : A.natCount (M (k + 1)) ≠ 0)
    dsimp only [Function.comp_def]
    rw [show k + 1 + d = k + (d + 1) by omega]
    field_simp
  have hρ2 := hstep_d 1 hM_ratio
  have hρ3 := hstep_d 2 hρ2
  have hinv_q : Filter.Tendsto (fun k ↦ (1 : ℝ) / (q k : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, one_div] using
      tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hq_top)
  let G : ℕ → ℝ := fun k ↦
    ((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M k) : ℝ)) * α k +
    2 * ((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M k) : ℝ)) * α k * ((1 : ℝ) / (q k : ℝ)) +
    max 0 (((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M (k - 1)) : ℝ)) * α (k - 1) -
      ((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M k) : ℝ)) * α k) +
    12 * ((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M k) : ℝ)) * ((1 : ℝ) / (q k : ℝ))
  have hG_lim : Filter.Tendsto G Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun k ↦ ((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M k) : ℝ)) * α k)
        Filter.atTop (nhds 1) := by simpa using hρ2.mul hα_lim
    have h3l : Filter.Tendsto
        (fun k ↦ ((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M (k - 1)) : ℝ)) * α (k - 1))
        Filter.atTop (nhds 1) := by
      have hshift := (hρ3.mul hα_lim).comp (Filter.tendsto_sub_atTop_nat 1)
      rw [mul_one] at hshift
      refine hshift.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      dsimp only [Function.comp_def]
      rw [show k - 1 + 3 = k + 2 by omega]
    have h2 : Filter.Tendsto (fun k ↦ 2 * ((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M k) : ℝ)) *
        α k * ((1 : ℝ) / (q k : ℝ))) Filter.atTop (nhds 0) := by
      simpa [mul_assoc] using (h1.const_mul 2).mul hinv_q
    have h3 : Filter.Tendsto (fun k ↦ max (0 : ℝ) (((A.natCount (M (k + 2)) : ℝ) /
        (A.natCount (M (k - 1)) : ℝ)) * α (k - 1) -
        ((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M k) : ℝ)) * α k))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).max (h3l.sub h1)
    have h4 : Filter.Tendsto (fun k ↦ 12 * ((A.natCount (M (k + 2)) : ℝ) / (A.natCount (M k) : ℝ)) *
        ((1 : ℝ) / (q k : ℝ))) Filter.atTop (nhds 0) := by
      simpa [mul_assoc] using (hρ2.const_mul 12).mul hinv_q
    simpa [G] using ((h1.add h2).add h3).add h4
  have hH_lim : Filter.Tendsto
      (fun k ↦ (1 / (1 - (1 : ℝ) / (q (k + 1) : ℝ))) * G (k + 1)) Filter.atTop (nhds 1) := by
    have hinv1 := hinv_q.comp (Filter.tendsto_add_atTop_nat 1)
    have hden : Filter.Tendsto (fun k ↦ 1 - (1 : ℝ) / (q (k + 1) : ℝ)) Filter.atTop (nhds 1) := by
      simpa [Function.comp_def] using tendsto_const_nhds.sub hinv1
    have hfac : Filter.Tendsto (fun k ↦ 1 / (1 - (1 : ℝ) / (q (k + 1) : ℝ)))
        Filter.atTop (nhds 1) := by
      simpa only [one_div, inv_one] using hden.inv₀ one_ne_zero
    simpa using hfac.mul (hG_lim.comp (Filter.tendsto_add_atTop_nat 1))
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp
    (((tendsto_order.mp hG_lim).2 c hc).and ((tendsto_order.mp hH_lim).2 c hc))
  set K₀ := max K₁ 1
  refine Filter.eventually_atTop.mpr ⟨((q K₀ * M K₀ : ℕ) : ℝ), fun x hx ↦ ?_⟩
  have hex : ∃ j : ℕ, x < ((q j * M j : ℕ) : ℝ) := by
    obtain ⟨j, hj⟩ := hqM_unb ⌊x⌋₊
    exact ⟨j, (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hj)⟩
  set k₁ := Nat.find hex
  have hk₁_gt : x < ((q k₁ * M k₁ : ℕ) : ℝ) := Nat.find_spec hex
  have hqM_mono : StrictMono (fun j ↦ q j * M j) := strictMono_nat_of_lt_succ fun j ↦ by
    nlinarith [hM_pos (j + 1), hq8 (j + 1), hgrow j]
  have hk₁_ge : K₀ < k₁ := by
    by_contra hle
    have h1 : ((q k₁ * M k₁ : ℕ) : ℝ) ≤ ((q K₀ * M K₀ : ℕ) : ℝ) := by
      exact_mod_cast hqM_mono.monotone (Nat.not_lt.mp hle)
    linarith
  set k := k₁ - 1
  have hk_succ : k + 1 = k₁ := Nat.sub_add_cancel (by omega)
  have hx_lo : ((q k * M k : ℕ) : ℝ) ≤ x := by
    by_contra hlt
    exact Nat.find_min hex (by omega : k < k₁) (lt_of_not_ge hlt)
  have hx_hi : x ≤ ((q (k + 1) * M (k + 1) : ℕ) : ℝ) := (hk_succ ▸ hk₁_gt).le
  by_cases hx_mid : x ≤ (((q (k + 1) - 1 : ℕ) * M (k + 1) : ℕ) : ℝ)
  · exact (adapted_pointwise_main_bound hM_pos hq8 hgrow hU_sub hAk_pos hM_le2 hU_le2
      (by omega : 1 ≤ k) hx_lo hx_mid).trans_lt (hK₁ k (by omega)).1
  · push Not at hx_mid
    set y : ℝ := ((q (k + 1) * M (k + 1) : ℕ) : ℝ)
    have hy_hi : y ≤ (((q (k + 2) - 1 : ℕ) * M (k + 2) : ℕ) : ℝ) := by
      have hq_k2 : 1 ≤ q (k + 2) - 1 := by have := hq8 (k + 2); omega
      have h1 : q (k + 1) * M (k + 1) ≤ (q (k + 2) - 1) * M (k + 2) :=
        (hgrow (k + 1)).trans (Nat.le_mul_of_pos_left (M (k + 2)) hq_k2)
      dsimp only [y]
      exact_mod_cast h1
    have hy_G := adapted_pointwise_main_bound hM_pos hq8 hgrow hU_sub hAk_pos hM_le2 hU_le2
      (by omega : 1 ≤ k + 1) le_rfl hy_hi
    have hq_kp1_ge8 : (8 : ℝ) ≤ (q (k + 1) : ℝ) := by exact_mod_cast hq8 (k + 1)
    have hy_pos : 0 < y := by
      dsimp only [y]
      exact_mod_cast Nat.mul_pos (by have := hq8 (k + 1); omega) (hM_pos (k + 1))
    have hx_pos : 0 < x := lt_of_lt_of_le
      (by exact_mod_cast Nat.mul_pos (by have := hq8 k; omega) (hM_pos k)) hx_lo
    have hx_ge_frac : (1 - (1 : ℝ) / (q (k + 1) : ℝ)) * y ≤ x := by
      have hsub : ((q (k + 1) - 1 : ℕ) : ℝ) = (q (k + 1) : ℝ) - 1 := by
        rw [Nat.cast_sub (by have := hq8 (k + 1); omega)]; norm_num
      have h1 : (((q (k + 1) - 1 : ℕ) * M (k + 1) : ℕ) : ℝ) =
          (1 - (1 : ℝ) / (q (k + 1) : ℝ)) * y := by
        dsimp only [y]; push_cast; rw [hsub]; field_simp
      linarith
    have hprod_mono : (A.realCount x * B.realCount x : ℝ) ≤
        (A.realCount y * B.realCount y : ℝ) := by
      exact_mod_cast Nat.mul_le_mul (A.realCount_mono hx_hi) (B.realCount_mono hx_hi)
    have hden_pos : 0 < 1 - (1 : ℝ) / (q (k + 1) : ℝ) := by
      have h1 : (1 : ℝ) / (q (k + 1) : ℝ) ≤ 1 / 8 :=
        one_div_le_one_div_of_le (by norm_num) hq_kp1_ge8
      linarith
    have hden_ne : 1 - (1 : ℝ) / (q (k + 1) : ℝ) ≠ 0 := hden_pos.ne'
    have hy_ne : y ≠ 0 := hy_pos.ne'
    calc (A.realCount x * B.realCount x : ℝ) / x
        ≤ (A.realCount y * B.realCount y : ℝ) / ((1 - (1 : ℝ) / (q (k + 1) : ℝ)) * y) :=
          div_le_div₀ (by positivity) hprod_mono (mul_pos hden_pos hy_pos) hx_ge_frac
      _ = (1 / (1 - (1 : ℝ) / (q (k + 1) : ℝ))) * ((A.realCount y * B.realCount y : ℝ) / y) := by
          field_simp
      _ ≤ (1 / (1 - (1 : ℝ) / (q (k + 1) : ℝ))) * G (k + 1) :=
          mul_le_mul_of_nonneg_left hy_G (by positivity)
      _ < c := (hK₁ k (by omega)).2

/-- Equivalence between exact additive complementation and full modular-covering asymptotics under
doubling regularity: for an infinite subset `A : Set ℕ` satisfying
`(A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ) → 1`, `A` admits an exact additive complement
`B ⊆ Set.Ici 1` if and only if `(A.natCount m * A.modCoverNum m : ℝ) / m → 1` as `m → ∞`. -/
theorem ruzsa_theoremB_a_iff_b {A : Set ℕ} (hA_inf : A.Infinite)
    (hdoub : Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1)) :
    (∃ B : Set ℕ, B ⊆ Set.Ici 1 ∧ A.IsExactAdditiveComplement B) ↔
      Filter.Tendsto (fun m : ℕ ↦ (A.natCount m * A.modCoverNum m : ℝ) / (m : ℝ))
        Filter.atTop (nhds 1) := by
  refine ⟨fun ⟨_, _, hAB⟩ ↦ ruzsa_theoremB_a_imp_b hA_inf hdoub hAB, fun hb ↦ ?_⟩
  obtain ⟨m, hm_pos, hm_mono, hstep, hL⟩ := ruzsa_theoremB_b_imp_c hdoub hb
  exact ruzsa_theoremB_c_imp_a hA_inf hdoub hm_pos hm_mono hstep hL

/-- Equivalence between full and subsequential modular-covering asymptotics under doubling
regularity: for an infinite subset `A : Set ℕ` satisfying
`(A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ) → 1`,
`(A.natCount m * A.modCoverNum m : ℝ) / m → 1` holds if and only if there exists a strictly
increasing sequence `m` of positive integers with `A(m_{i+1}) / A(m_i) → 1` and
`A(m_i) * L(m_i) / m_i → 1`. -/
theorem ruzsa_theoremB_b_iff_c {A : Set ℕ} (hA_inf : A.Infinite)
    (hdoub : Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun m : ℕ ↦ (A.natCount m * A.modCoverNum m : ℝ) / (m : ℝ))
      Filter.atTop (nhds 1) ↔
    ∃ m : ℕ → ℕ, (∀ i, 1 ≤ m i) ∧ StrictMono m ∧
      Filter.Tendsto (fun i : ℕ ↦ (A.natCount (m (i + 1)) : ℝ) / (A.natCount (m i) : ℝ))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun i : ℕ ↦ (A.natCount (m i) * A.modCoverNum (m i) : ℝ) / (m i : ℝ))
        Filter.atTop (nhds 1) := by
  refine ⟨ruzsa_theoremB_b_imp_c hdoub, ?_⟩
  rintro ⟨m, hm_pos, hm_mono, hstep, hL⟩
  obtain ⟨_, _, hAB⟩ := ruzsa_theoremB_c_imp_a hA_inf hdoub hm_pos hm_mono hstep hL
  exact ruzsa_theoremB_a_imp_b hA_inf hdoub hAB

/-- Ruzsa's three-way modular-covering equivalence (`List.TFAE`) for an infinite subset
`A : Set ℕ` satisfying `(A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ) → 1`: existence of a
positive-integer exact additive complement, full modular-covering asymptotics, and subsequential
modular-covering asymptotics are mutually equivalent. -/
theorem ruzsa_theoremB_tfae {A : Set ℕ} (hA_inf : A.Infinite)
    (hdoub : Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1)) :
    List.TFAE
      [∃ B : Set ℕ, B ⊆ Set.Ici 1 ∧ A.IsExactAdditiveComplement B,
       Filter.Tendsto (fun m : ℕ ↦ (A.natCount m * A.modCoverNum m : ℝ) / (m : ℝ))
         Filter.atTop (nhds 1),
       ∃ m : ℕ → ℕ, (∀ i, 1 ≤ m i) ∧ StrictMono m ∧
         Filter.Tendsto (fun i : ℕ ↦ (A.natCount (m (i + 1)) : ℝ) / (A.natCount (m i) : ℝ))
           Filter.atTop (nhds 1) ∧
         Filter.Tendsto (fun i : ℕ ↦ (A.natCount (m i) * A.modCoverNum (m i) : ℝ) / (m i : ℝ))
           Filter.atTop (nhds 1)] := by
  have hab := ruzsa_theoremB_a_iff_b hA_inf hdoub
  have hbc := ruzsa_theoremB_b_iff_c hA_inf hdoub
  refine List.tfae_of_forall
    (b := Filter.Tendsto (fun m : ℕ ↦ (A.natCount m * A.modCoverNum m : ℝ) / (m : ℝ))
      Filter.atTop (nhds 1)) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact hab
  · exact Iff.rfl
  · exact hbc.symm

end TheoremB

end Papers.arxiv_2209_08509
