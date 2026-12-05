module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lele Liu, Shengming Hu, Changxiang He,
   "Maximum principal ratio of the signless Laplacian of graphs", arXiv:2204.04650,
   https://arxiv.org/abs/2204.04650, DOI: https://doi.org/10.1016/j.laa.2022.08.026. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04650.Defs

import Mathlib.Analysis.Real.Sqrt

/-!
# Preliminaries for the Maximum Signless Laplacian Principal Ratio

This module formalizes Section 2 of Lele Liu, Shengming Hu, and Changxiang He,
*Maximum principal ratio of the signless Laplacian of graphs* (`arXiv:2204.04650`):
properties of the spectral parameter `σ(q)` and recurrence `U_i(q)`, Lemma 2.1 (`lem:gamma`),
Remark 2.1 (principal ratio of kite graphs `P_k · K_s`), Lemma 2.2 (`lem:bound-Ui`), and the
Section 3 lower bound `q_1(G) > 4` for extremal graphs of order `n ≥ 6`.

## Main declarations

- **Properties of `sigma` and `USeq`**: `sigma_gt_one`, `sigma_add_inv`, `USeq_zero`, `USeq_one`,
  `USeq_succ_succ`, `USeq_pos`, `USeq_lt_succ`, `USeq_strictMono_q`, `le_of_USeq_le`,
  `lt_of_USeq_lt`.
- **Lemma 2.1 (`lem:gamma`)**: `lem_gamma`, `lem_gamma_eq_of_pendantPath`, `pendantPath_entry_eq`,
  `pendantPath_principalRatio_ge`, `pendantPath_principalRatio_ge_USeq`.
- **Remark 2.1 (Kite graphs)**: `kiteGraph_principalRatio_eq`.
- **Lemma 2.2 (`lem:bound-Ui`)**: `lem_bound_Ui`, `lem_bound_Ui_strict`.
- **Section 3 remark**: `extremal_q_gt_four`.
-/

public section

open SimpleGraph Matrix
open scoped BigOperators Matrix

namespace Papers.arxiv_2204_04650

/-! ### 1. Properties of `sigma` and `USeq` -/

section SigmaAndUSeq

/-- For `q > 4`, `σ(q) > 1`. -/
theorem sigma_gt_one {q : ℝ} (hq : 4 < q) : 1 < sigma q := by
  rw [sigma_def]
  have hdisc : 0 < q ^ 2 - 4 * q := by nlinarith
  have hsqrt : 0 < Real.sqrt (q ^ 2 - 4 * q) := Real.sqrt_pos.mpr hdisc
  linarith

/-- For `q > 4`, `σ(q) > 0`. -/
theorem sigma_pos {q : ℝ} (hq : 4 < q) : 0 < sigma q :=
  lt_trans zero_lt_one (sigma_gt_one hq)

/-- For `q > 4`, `σ(q)² = (q - 2) * σ(q) - 1`. -/
theorem sigma_sq {q : ℝ} (hq : 4 < q) : sigma q ^ 2 = (q - 2) * sigma q - 1 := by
  rw [sigma_def]
  have hdisc : 0 ≤ q ^ 2 - 4 * q := by nlinarith
  have hsq : Real.sqrt (q ^ 2 - 4 * q) ^ 2 = q ^ 2 - 4 * q := Real.sq_sqrt hdisc
  nlinarith

/-- For `q > 4`, `σ(q) + σ(q)⁻¹ = q - 2`. -/
theorem sigma_add_inv {q : ℝ} (hq : 4 < q) : sigma q + (sigma q)⁻¹ = q - 2 := by
  have hs : sigma q ≠ 0 := (sigma_pos hq).ne'
  have hsq := sigma_sq hq
  field_simp [hs]
  linarith

/-- For `q > 4`, `σ(q) - σ(q)⁻¹ > 0`. -/
theorem sigma_sub_inv_pos {q : ℝ} (hq : 4 < q) : 0 < sigma q - (sigma q)⁻¹ := by
  have hs1 : 1 < sigma q := sigma_gt_one hq
  have hinv : (sigma q)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs1
  linarith

/-- `USeq q 0 = 1` for `q > 4`. -/
theorem USeq_zero {q : ℝ} (hq : 4 < q) : USeq q 0 = 1 := by
  rw [USeq_def]
  have hden : sigma q - (sigma q)⁻¹ ≠ 0 := (sigma_sub_inv_pos hq).ne'
  simp only [Nat.zero_add, pow_one, pow_zero, add_sub_cancel_right]
  exact div_self hden

/-- `USeq q 1 = q - 1` for `q > 4`. -/
theorem USeq_one {q : ℝ} (hq : 4 < q) : USeq q 1 = q - 1 := by
  rw [USeq_def]
  have hden : sigma q - (sigma q)⁻¹ ≠ 0 := (sigma_sub_inv_pos hq).ne'
  have hadd := sigma_add_inv hq
  have hnum : sigma q ^ 2 - (sigma q)⁻¹ ^ 2 + sigma q ^ 1 - (sigma q)⁻¹ ^ 1 =
      (sigma q + (sigma q)⁻¹ + 1) * (sigma q - (sigma q)⁻¹) := by ring
  rw [show (1 : ℕ) + 1 = 2 from rfl, hnum, mul_div_cancel_right₀ _ hden, hadd]
  ring

/-- Recurrence relation `USeq q (i + 2) = (q - 2) * USeq q (i + 1) - USeq q i` for `q > 4`. -/
theorem USeq_succ_succ {q : ℝ} (hq : 4 < q) (i : ℕ) :
    USeq q (i + 2) = (q - 2) * USeq q (i + 1) - USeq q i := by
  rw [USeq_def, USeq_def, USeq_def]
  have hs : sigma q ≠ 0 := (sigma_pos hq).ne'
  have h1 : sigma q ^ (i + 3) = (q - 2) * sigma q ^ (i + 2) - sigma q ^ (i + 1) := by
    have : sigma q ^ 2 = (q - 2) * sigma q - 1 := sigma_sq hq
    calc sigma q ^ (i + 3) = sigma q ^ (i + 1) * sigma q ^ 2 := by ring
      _ = sigma q ^ (i + 1) * ((q - 2) * sigma q - 1) := by rw [this]
      _ = (q - 2) * sigma q ^ (i + 2) - sigma q ^ (i + 1) := by ring
  have h2 : sigma q ^ (i + 2) = (q - 2) * sigma q ^ (i + 1) - sigma q ^ i := by
    have : sigma q ^ 2 = (q - 2) * sigma q - 1 := sigma_sq hq
    calc sigma q ^ (i + 2) = sigma q ^ i * sigma q ^ 2 := by ring
      _ = sigma q ^ i * ((q - 2) * sigma q - 1) := by rw [this]
      _ = (q - 2) * sigma q ^ (i + 1) - sigma q ^ i := by ring
  have hinv_sq : (sigma q)⁻¹ ^ 2 = (q - 2) * (sigma q)⁻¹ - 1 := by
    field_simp [hs]
    nlinarith [sigma_sq hq]
  have h3 : (sigma q)⁻¹ ^ (i + 3) = (q - 2) * (sigma q)⁻¹ ^ (i + 2) - (sigma q)⁻¹ ^ (i + 1) := by
    calc (sigma q)⁻¹ ^ (i + 3) = (sigma q)⁻¹ ^ (i + 1) * (sigma q)⁻¹ ^ 2 := by ring
      _ = (sigma q)⁻¹ ^ (i + 1) * ((q - 2) * (sigma q)⁻¹ - 1) := by rw [hinv_sq]
      _ = (q - 2) * (sigma q)⁻¹ ^ (i + 2) - (sigma q)⁻¹ ^ (i + 1) := by ring
  have h4 : (sigma q)⁻¹ ^ (i + 2) = (q - 2) * (sigma q)⁻¹ ^ (i + 1) - (sigma q)⁻¹ ^ i := by
    calc (sigma q)⁻¹ ^ (i + 2) = (sigma q)⁻¹ ^ i * (sigma q)⁻¹ ^ 2 := by ring
      _ = (sigma q)⁻¹ ^ i * ((q - 2) * (sigma q)⁻¹ - 1) := by rw [hinv_sq]
      _ = (q - 2) * (sigma q)⁻¹ ^ (i + 1) - (sigma q)⁻¹ ^ i := by ring
  rw [← mul_div_assoc, ← sub_div]
  congr 1
  simp only [show i + 2 + 1 = i + 3 from rfl, show i + 1 + 1 = i + 2 from rfl]
  linarith

/-- For `q > 4`, `0 < USeq q i` and `USeq q i < USeq q (i + 1)` for all `i : ℕ`. -/
theorem USeq_pos_and_lt_succ {q : ℝ} (hq : 4 < q) (i : ℕ) :
    0 < USeq q i ∧ USeq q i < USeq q (i + 1) := by
  induction i with
  | zero =>
      rw [USeq_zero hq, USeq_one hq]
      constructor <;> linarith
  | succ i ih =>
      refine ⟨lt_trans ih.1 ih.2, ?_⟩
      rw [USeq_succ_succ hq i]
      nlinarith [ih.1, ih.2]

/-- `USeq q i > 0` for `q > 4`. -/
theorem USeq_pos {q : ℝ} (hq : 4 < q) (i : ℕ) : 0 < USeq q i :=
  (USeq_pos_and_lt_succ hq i).1

/-- `USeq q i < USeq q (i + 1)` for `q > 4`. -/
theorem USeq_lt_succ {q : ℝ} (hq : 4 < q) (i : ℕ) : USeq q i < USeq q (i + 1) :=
  (USeq_pos_and_lt_succ hq i).2

/-- Consecutive ratios `USeq q (i + 1) / USeq q i` are strictly increasing in `q > 4`. -/
theorem USeq_ratio_strictMono_q {q₁ q₂ : ℝ} (hq₁ : 4 < q₁) (h12 : q₁ < q₂) (i : ℕ) :
    USeq q₁ (i + 1) / USeq q₁ i < USeq q₂ (i + 1) / USeq q₂ i := by
  have hq₂ : 4 < q₂ := lt_trans hq₁ h12
  induction i with
  | zero =>
      rw [USeq_zero hq₁, USeq_one hq₁, USeq_zero hq₂, USeq_one hq₂, div_one, div_one]
      linarith
  | succ i ih =>
      have h1 : USeq q₁ (i + 2) / USeq q₁ (i + 1) = (q₁ - 2) - (USeq q₁ (i + 1) / USeq q₁ i)⁻¹ := by
        rw [USeq_succ_succ hq₁ i, sub_div, mul_div_cancel_right₀ _ (USeq_pos hq₁ (i + 1)).ne',
          inv_div]
      have h2 : USeq q₂ (i + 2) / USeq q₂ (i + 1) = (q₂ - 2) - (USeq q₂ (i + 1) / USeq q₂ i)⁻¹ := by
        rw [USeq_succ_succ hq₂ i, sub_div, mul_div_cancel_right₀ _ (USeq_pos hq₂ (i + 1)).ne',
          inv_div]
      have hr1_pos : 0 < USeq q₁ (i + 1) / USeq q₁ i :=
        div_pos (USeq_pos hq₁ (i + 1)) (USeq_pos hq₁ i)
      have hinv : (USeq q₂ (i + 1) / USeq q₂ i)⁻¹ < (USeq q₁ (i + 1) / USeq q₁ i)⁻¹ :=
        inv_strictAnti₀ hr1_pos ih
      rw [h1, h2]
      linarith

/-- For `1 ≤ i`, `q ↦ USeq q i` is strictly increasing on `(4, ∞)`. -/
theorem USeq_strictMono_q {q₁ q₂ : ℝ} (hq₁ : 4 < q₁) (h12 : q₁ < q₂) {i : ℕ} (hi : 1 ≤ i) :
    USeq q₁ i < USeq q₂ i := by
  have hq₂ : 4 < q₂ := lt_trans hq₁ h12
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  induction m with
  | zero =>
      rw [USeq_one hq₁, USeq_one hq₂]
      linarith
  | succ m ih =>
      have hratio := USeq_ratio_strictMono_q hq₁ h12 (m + 1)
      have hprev : USeq q₁ (m + 1) < USeq q₂ (m + 1) := ih (by omega)
      have hp1 : 0 < USeq q₁ (m + 1) := USeq_pos hq₁ (m + 1)
      have hp2 : 0 < USeq q₂ (m + 1) := USeq_pos hq₂ (m + 1)
      have hr1 : 0 < USeq q₁ (m + 2) / USeq q₁ (m + 1) :=
        div_pos (USeq_pos hq₁ (m + 2)) hp1
      have hmul : (USeq q₁ (m + 2) / USeq q₁ (m + 1)) * USeq q₁ (m + 1) <
          (USeq q₂ (m + 2) / USeq q₂ (m + 1)) * USeq q₂ (m + 1) :=
        mul_lt_mul'' hratio hprev hr1.le hp1.le
      rwa [div_mul_cancel₀ _ hp1.ne', div_mul_cancel₀ _ hp2.ne'] at hmul

/-- If `USeq q₁ i ≤ USeq q₂ i` with `1 ≤ i` and `4 < q₂`, then `q₁ ≤ q₂`. -/
theorem le_of_USeq_le {q₁ q₂ : ℝ} (hq₂ : 4 < q₂) {i : ℕ} (hi : 1 ≤ i)
    (hU : USeq q₁ i ≤ USeq q₂ i) : q₁ ≤ q₂ := by
  by_contra hlt
  push Not at hlt
  linarith [USeq_strictMono_q hq₂ hlt hi]

/-- If `USeq q₁ i < USeq q₂ i` with `1 ≤ i` and `4 < q₂`, then `q₁ < q₂`. -/
theorem lt_of_USeq_lt {q₁ q₂ : ℝ} (hq₂ : 4 < q₂) {i : ℕ} (hi : 1 ≤ i)
    (hU : USeq q₁ i < USeq q₂ i) : q₁ < q₂ := by
  by_contra hge
  push Not at hge
  rcases hge.eq_or_lt with rfl | hgt
  · exact lt_irrefl _ hU
  · linarith [USeq_strictMono_q hq₂ hgt hi]

end SigmaAndUSeq

/-! ### 2. Lemma 2.1 (`lem:gamma`) and Pendant Path Identities -/

section LemmaGamma

variable {V : Type*} [Fintype V]

/-- Eigenvalue inequality at the start of any path: `(q - 1) * x (v 0) ≥ x (v 1)` whenever
`G.Adj (v 0) (v 1)`. -/
theorem eig_ineq_path_zero {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {u w : V} (hadj : G.Adj u w) :
    normalizedQVec G hG w ≤ (G.signlessLapSpectralRadius - 1) * normalizedQVec G hG u := by
  let x := normalizedQVec G hG
  have heq := normalizedQVec_eig_eq hG u
  have hmem : w ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u w).mpr hadj
  have hdeg : (1 : ℝ) ≤ (G.degree u : ℝ) := by
    have : 1 ≤ G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, hmem⟩
    exact_mod_cast this
  have hsum : x w ≤ ∑ z ∈ G.neighborFinset u, x z :=
    Finset.single_le_sum (fun z _ ↦ (normalizedQVec_pos hG z).le) hmem
  have hxpos : 0 < x u := normalizedQVec_pos hG u
  nlinarith

/-- Eigenvalue equality at a degree-1 endpoint `u` adjacent to `w`:
`(q - 1) * x u = x w`. -/
theorem eig_eq_deg_one {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {u w : V} (hadj : G.Adj u w) (hdeg : G.degree u = 1) :
    (G.signlessLapSpectralRadius - 1) * normalizedQVec G hG u = normalizedQVec G hG w := by
  have heq := normalizedQVec_eig_eq hG u
  have hmem : w ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u w).mpr hadj
  have hcard : (G.neighborFinset u).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  have hnb : G.neighborFinset u = {w} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    rw [ha] at hmem
    rw [ha, Finset.mem_singleton.mp hmem]
  rw [hdeg, Nat.cast_one, one_mul, hnb, Finset.sum_singleton] at heq
  linarith

/-- Eigenvalue inequality at an internal path vertex `u` with two distinct neighbors `a ≠ b`:
`(q - 2) * x u ≥ x a + x b`. -/
theorem eig_ineq_path_internal {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {a u b : V} (ha : G.Adj u a) (hb : G.Adj u b) (hab : a ≠ b) :
    normalizedQVec G hG a + normalizedQVec G hG b ≤
      (G.signlessLapSpectralRadius - 2) * normalizedQVec G hG u := by
  classical
  let x := normalizedQVec G hG
  have heq := normalizedQVec_eig_eq hG u
  have hma : a ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u a).mpr ha
  have hmb : b ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u b).mpr hb
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset u := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hdeg : (2 : ℝ) ≤ (G.degree u : ℝ) := by
    have : 2 ≤ G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      calc 2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
        _ ≤ (G.neighborFinset u).card := Finset.card_le_card hsub
    exact_mod_cast this
  have hsum : x a + x b ≤ ∑ z ∈ G.neighborFinset u, x z := by
    calc x a + x b = ∑ z ∈ ({a, b} : Finset V), x z := (Finset.sum_pair hab).symm
      _ ≤ ∑ z ∈ G.neighborFinset u, x z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ ↦ (normalizedQVec_pos hG z).le)
  have hxpos : 0 < x u := normalizedQVec_pos hG u
  nlinarith

/-- Eigenvalue equality at a degree-2 vertex `u` with distinct neighbors `a ≠ b`:
`(q - 2) * x u = x a + x b`. -/
theorem eig_eq_deg_two {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {a u b : V} (ha : G.Adj u a) (hb : G.Adj u b) (hab : a ≠ b) (hdeg : G.degree u = 2) :
    (G.signlessLapSpectralRadius - 2) * normalizedQVec G hG u =
      normalizedQVec G hG a + normalizedQVec G hG b := by
  classical
  have heq := normalizedQVec_eig_eq hG u
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset u := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (SimpleGraph.mem_neighborFinset G u _).mpr ha
    · exact (SimpleGraph.mem_neighborFinset G u _).mpr hb
  have hnb : G.neighborFinset u = {a, b} := by
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hab]
  rw [hdeg, Nat.cast_ofNat, hnb, Finset.sum_pair hab] at heq
  linarith

/-- Stepwise inequality along any simple path `v : Fin k → V`:
`USeq q i * x (v (i + 1)) ≤ USeq q (i + 1) * x (v i)` for `i + 1 < k`. -/
theorem path_USeq_step_le {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hq : 4 < G.signlessLapSpectralRadius) {k : ℕ} {v : Fin k → V}
    (hinj : Function.Injective v)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)) :
    ∀ (i : ℕ) (hi : i + 1 < k),
      USeq G.signlessLapSpectralRadius i * normalizedQVec G hG (v ⟨i + 1, hi⟩) ≤
        USeq G.signlessLapSpectralRadius (i + 1) * normalizedQVec G hG (v ⟨i, by omega⟩) := by
  intro i
  induction i with
  | zero =>
      intro hi
      rw [USeq_zero hq, one_mul, USeq_one hq]
      exact eig_ineq_path_zero hG (hadj 0 hi)
  | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hne : v ⟨i, by omega⟩ ≠ v ⟨i + 2, hi⟩ := fun h ↦ by
        have := congrArg Fin.val (hinj h); dsimp at this; omega
      have hstep := eig_ineq_path_internal hG (hadj i (by omega)).symm (hadj (i + 1) hi) hne
      have hrec := USeq_succ_succ hq i
      have hUi1_pos : 0 < USeq G.signlessLapSpectralRadius (i + 1) := USeq_pos hq (i + 1)
      change USeq G.signlessLapSpectralRadius (i + 1) * normalizedQVec G hG (v ⟨i + 2, hi⟩) ≤
        USeq G.signlessLapSpectralRadius (i + 2) * normalizedQVec G hG (v ⟨i + 1, by omega⟩)
      change normalizedQVec G hG (v ⟨i, by omega⟩) + normalizedQVec G hG (v ⟨i + 2, hi⟩) ≤
        (G.signlessLapSpectralRadius - 2) * normalizedQVec G hG (v ⟨i + 1, by omega⟩) at hstep
      have hmul := mul_le_mul_of_nonneg_left hstep hUi1_pos.le
      rw [hrec]
      linarith

/-- Telescoping bound along any simple path `v : Fin k → V`:
`x (v j) ≤ USeq q j * x (v 0)` for all `j < k`. -/
theorem path_USeq_le {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hq : 4 < G.signlessLapSpectralRadius) {k : ℕ} {v : Fin k → V}
    (hinj : Function.Injective v)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)) :
    ∀ (j : ℕ) (hj : j < k),
      normalizedQVec G hG (v ⟨j, hj⟩) ≤
        USeq G.signlessLapSpectralRadius j * normalizedQVec G hG (v ⟨0, by omega⟩) := by
  intro j
  induction j with
  | zero =>
      intro _
      rw [USeq_zero hq, one_mul]
  | succ j ih =>
      intro hj
      have hstep := path_USeq_step_le hG hq hinj hadj j hj
      have hprev := ih (by omega)
      have hUj_pos : 0 < USeq G.signlessLapSpectralRadius j := USeq_pos hq j
      have hUj1_pos : 0 < USeq G.signlessLapSpectralRadius (j + 1) := USeq_pos hq (j + 1)
      have hmul : USeq G.signlessLapSpectralRadius j * normalizedQVec G hG (v ⟨j + 1, hj⟩) ≤
          USeq G.signlessLapSpectralRadius j *
            (USeq G.signlessLapSpectralRadius (j + 1) * normalizedQVec G hG (v ⟨0, by omega⟩)) := by
        nlinarith
      exact le_of_mul_le_mul_left hmul hUj_pos

/-- Stepwise equality along a pendant path `v : Fin j → V`:
`USeq q i * x (v (i + 1)) = USeq q (i + 1) * x (v i)` for `i + 1 < j`. -/
theorem pendantPath_USeq_step_eq {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hq : 4 < G.signlessLapSpectralRadius) {j : ℕ} {v : Fin j → V}
    (hp : IsPendantPath G v) :
    ∀ (i : ℕ) (hi : i + 1 < j),
      USeq G.signlessLapSpectralRadius i * normalizedQVec G hG (v ⟨i + 1, hi⟩) =
        USeq G.signlessLapSpectralRadius (i + 1) * normalizedQVec G hG (v ⟨i, by omega⟩) := by
  have ⟨hinj, hadj, hdeg0, hdegi⟩ := (isPendantPath_def G v).mp hp
  intro i
  induction i with
  | zero =>
      intro hi
      rw [USeq_zero hq, one_mul, USeq_one hq]
      exact (eig_eq_deg_one hG (hadj 0 hi) (hdeg0 (by omega))).symm
  | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hne : v ⟨i, by omega⟩ ≠ v ⟨i + 2, hi⟩ := fun h ↦ by
        have := congrArg Fin.val (hinj h); dsimp at this; omega
      have hstep := eig_eq_deg_two hG (hadj i (by omega)).symm (hadj (i + 1) hi) hne
        (hdegi (i + 1) (by omega) hi)
      have hrec := USeq_succ_succ hq i
      change USeq G.signlessLapSpectralRadius (i + 1) * normalizedQVec G hG (v ⟨i + 2, hi⟩) =
        USeq G.signlessLapSpectralRadius (i + 2) * normalizedQVec G hG (v ⟨i + 1, by omega⟩)
      change (G.signlessLapSpectralRadius - 2) * normalizedQVec G hG (v ⟨i + 1, by omega⟩) =
        normalizedQVec G hG (v ⟨i, by omega⟩) + normalizedQVec G hG (v ⟨i + 2, hi⟩) at hstep
      have hmul := congrArg (USeq G.signlessLapSpectralRadius (i + 1) * ·) hstep
      rw [hrec]
      linarith

/-- Exact formula along a pendant path `v : Fin j → V`:
`x (v i) = USeq q i * x (v 0)` for all `i < j`. -/
theorem pendantPath_entry_eq {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hq : 4 < G.signlessLapSpectralRadius) {j : ℕ} {v : Fin j → V}
    (hp : IsPendantPath G v) (i : ℕ) (hi : i < j) :
    normalizedQVec G hG (v ⟨i, hi⟩) =
      USeq G.signlessLapSpectralRadius i * normalizedQVec G hG (v ⟨0, by omega⟩) := by
  induction i with
  | zero =>
      rw [USeq_zero hq, one_mul]
  | succ i ih =>
      have hstep := pendantPath_USeq_step_eq hG hq hp i hi
      have hprev := ih (by omega)
      have hUi_pos : 0 < USeq G.signlessLapSpectralRadius i := USeq_pos hq i
      have hmul : USeq G.signlessLapSpectralRadius i * normalizedQVec G hG (v ⟨i + 1, hi⟩) =
          USeq G.signlessLapSpectralRadius i *
            (USeq G.signlessLapSpectralRadius (i + 1) * normalizedQVec G hG (v ⟨0, by omega⟩)) := by
        rw [hstep, hprev]; ring
      exact mul_left_cancel₀ hUi_pos.ne' hmul

/-- Along a pendant path with `q > 4`, eigenvector entries are strictly increasing:
`x (v i) < x (v (i + 1))`. -/
theorem pendantPath_entry_strictMono {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hq : 4 < G.signlessLapSpectralRadius) {j : ℕ} {v : Fin j → V}
    (hp : IsPendantPath G v) {i : ℕ} (hi : i + 1 < j) :
    normalizedQVec G hG (v ⟨i, by omega⟩) < normalizedQVec G hG (v ⟨i + 1, hi⟩) := by
  rw [pendantPath_entry_eq hG hq hp i (by omega), pendantPath_entry_eq hG hq hp (i + 1) hi]
  exact mul_lt_mul_of_pos_right (USeq_lt_succ hq i) (normalizedQVec_pos hG _)

/-- Lower bound on `principalRatio G hG` from any pendant path `v : Fin j → V` (`1 ≤ j`):
`USeq q (j - 1) / x (v (j - 1)) ≤ principalRatio G hG`. -/
theorem pendantPath_principalRatio_ge {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hq : 4 < G.signlessLapSpectralRadius) {j : ℕ} (hj : 1 ≤ j) {v : Fin j → V}
    (hp : IsPendantPath G v) :
    USeq G.signlessLapSpectralRadius (j - 1) / normalizedQVec G hG (v ⟨j - 1, by omega⟩) ≤
      principalRatio G hG := by
  have heq := pendantPath_entry_eq hG hq hp (j - 1) (by omega)
  have hx0 : 0 < normalizedQVec G hG (v ⟨0, by omega⟩) := normalizedQVec_pos hG _
  have hxj : 0 < normalizedQVec G hG (v ⟨j - 1, by omega⟩) := normalizedQVec_pos hG _
  have hdiv : USeq G.signlessLapSpectralRadius (j - 1) / normalizedQVec G hG (v ⟨j - 1, by omega⟩) =
      (normalizedQVec G hG (v ⟨0, by omega⟩))⁻¹ := by
    rw [heq]
    field_simp [hx0.ne', (USeq_pos hq (j - 1)).ne']
  rw [hdiv]
  exact inv_normalizedQVec_le_principalRatio hG (v ⟨0, by omega⟩)

/-- Consequence of `pendantPath_principalRatio_ge`: `USeq q (j - 1) ≤ principalRatio G hG`. -/
theorem pendantPath_principalRatio_ge_USeq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hq : 4 < G.signlessLapSpectralRadius) {j : ℕ} (hj : 1 ≤ j)
    {v : Fin j → V} (hp : IsPendantPath G v) :
    USeq G.signlessLapSpectralRadius (j - 1) ≤ principalRatio G hG := by
  have h1 := pendantPath_principalRatio_ge hG hq hj hp
  have hx_le : normalizedQVec G hG (v ⟨j - 1, by omega⟩) ≤ 1 := normalizedQVec_le_one hG _
  have hx_pos : 0 < normalizedQVec G hG (v ⟨j - 1, by omega⟩) := normalizedQVec_pos hG _
  have hU_pos : 0 < USeq G.signlessLapSpectralRadius (j - 1) := USeq_pos hq (j - 1)
  have h2 : USeq G.signlessLapSpectralRadius (j - 1) ≤
      USeq G.signlessLapSpectralRadius (j - 1) / normalizedQVec G hG (v ⟨j - 1, by omega⟩) := by
    rw [le_div_iff₀ hx_pos]
    nlinarith
  exact h2.trans h1

/-- **Lemma 2.1 (`lem:gamma`, inequality)**: Let `G` be a connected graph with `q_1(G) > 4`, and
let `v : Fin k → V` be a shortest path from a minimum-entry vertex `v 0` to a maximum-entry vertex
`v (k - 1)` of the normalized principal `Q`-eigenvector `x` (`x (v (k - 1)) = 1`). Then for every
`1 ≤ j ≤ k`, `γ(G) ≤ U_{j-1}(G) / x (v (j - 1))`. -/
theorem lem_gamma {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hq : 4 < G.signlessLapSpectralRadius) {k : ℕ} (hk : 1 ≤ k) {v : Fin k → V}
    (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) = @minEntry V _ hG.nonempty (normalizedQVec G hG))
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    principalRatio G hG ≤
      USeq G.signlessLapSpectralRadius (j - 1) / normalizedQVec G hG (v ⟨j - 1, by omega⟩) := by
  have ⟨hinj, hadj, _⟩ := (isShortestPath_def G v).mp hv
  have hstep := path_USeq_le hG hq hinj hadj (j - 1) (by omega)
  have hx0_pos : 0 < normalizedQVec G hG (v ⟨0, by omega⟩) := normalizedQVec_pos hG _
  have hxj_pos : 0 < normalizedQVec G hG (v ⟨j - 1, by omega⟩) := normalizedQVec_pos hG _
  rw [principalRatio_eq_inv_minEntry_normalizedQVec hG, ← hmin, le_div_iff₀ hxj_pos]
  rw [inv_mul_le_iff₀ hx0_pos]
  linarith

/-- **Lemma 2.1 (`lem:gamma`, equality case)**: If moreover `v 0, ..., v (j - 1)` form a pendant
path in `G`, then `γ(G) = U_{j-1}(G) / x (v (j - 1))`. -/
theorem lem_gamma_eq_of_pendantPath {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hq : 4 < G.signlessLapSpectralRadius) {k : ℕ} (hk : 1 ≤ k) {v : Fin k → V}
    (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) = @minEntry V _ hG.nonempty (normalizedQVec G hG))
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hp : IsPendantPath G (fun i : Fin j ↦ v ⟨i.val, by omega⟩)) :
    principalRatio G hG =
      USeq G.signlessLapSpectralRadius (j - 1) / normalizedQVec G hG (v ⟨j - 1, by omega⟩) :=
  le_antisymm (lem_gamma hG hq hk hv hmin hj1 hjk)
    (pendantPath_principalRatio_ge hG hq hj1 hp)

end LemmaGamma

/-! ### 3. Remark 2.1: Principal Ratio of Kite Graphs -/

section KiteRatio

private def kiteSwapIso {k s : ℕ} {u w : Fin (k + s - 1)} (hu : k ≤ u.val) (hw : k ≤ w.val) :
    kiteGraph k s ≃g kiteGraph k s where
  toEquiv := Equiv.swap u w
  map_rel_iff' := by
    intro a b
    have hval : ∀ z : Fin (k + s - 1), k ≤ z.val → k ≤ (Equiv.swap u w z).val := by
      intro z hz
      by_cases hzu : z = u
      · subst hzu; simp [hw]
      · by_cases hzw : z = w
        · subst hzw; simp [hu]
        · rw [Equiv.swap_apply_of_ne_of_ne hzu hzw]; exact hz
    have hlt : ∀ z : Fin (k + s - 1), z.val < k → Equiv.swap u w z = z := by
      intro z hz
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ by subst h; omega) (fun h ↦ by subst h; omega)
    simp only [kiteGraph_adj]
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨fun heq ↦ hne (congrArg (Equiv.swap u w) heq), ?_⟩
      rcases h with ⟨ha, hb, hadj⟩ | ⟨ha, hb⟩
      · have hfa : Equiv.swap u w a = a := by
          by_cases h1 : k ≤ a.val
          · have := hval a h1; omega
          · exact hlt a (by omega)
        have hfb : Equiv.swap u w b = b := by
          by_cases h1 : k ≤ b.val
          · have := hval b h1; omega
          · exact hlt b (by omega)
        rw [hfa] at ha hadj
        rw [hfb] at hb hadj
        exact Or.inl ⟨ha, hb, hadj⟩
      · refine Or.inr ⟨?_, ?_⟩
        · by_contra hna
          have := hlt a (by omega); rw [this] at ha; omega
        · by_contra hnb
          have := hlt b (by omega); rw [this] at hb; omega
    · rintro ⟨hne, h⟩
      refine ⟨fun heq ↦ hne ((Equiv.swap u w).injective heq), ?_⟩
      rcases h with ⟨ha, hb, hadj⟩ | ⟨ha, hb⟩
      · rw [hlt a ha, hlt b hb]
        exact Or.inl ⟨ha, hb, hadj⟩
      · refine Or.inr ⟨?_, ?_⟩
        · by_cases h1 : k ≤ a.val
          · have := hval a h1; omega
          · rw [hlt a (by omega)]; exact ha
        · by_cases h1 : k ≤ b.val
          · have := hval b h1; omega
          · rw [hlt b (by omega)]; exact hb

/-- All non-attachment clique vertices of `kiteGraph k s` have the same entry in the normalized
principal `Q`-eigenvector. -/
theorem kiteGraph_clique_entries_eq {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    {u w : Fin (k + s - 1)} (hu : k ≤ u.val) (hw : k ≤ w.val) :
    normalizedQVec (kiteGraph k s) (kiteGraph_connected hk hs) u =
      normalizedQVec (kiteGraph k s) (kiteGraph_connected hk hs) w := by
  let H := kiteGraph k s
  have hH := kiteGraph_connected hk hs
  have : Nonempty (Fin (k + s - 1)) := hH.nonempty
  let e : H ≃g H := kiteSwapIso hu hw
  let x := principalQVec H hH
  let y : Fin (k + s - 1) → ℝ := fun z ↦ x (e.symm z)
  have hy_pos : ∀ z, 0 < y z := fun z ↦ principalQVec_pos hH (e.symm z)
  have hy1 : y ⬝ᵥ y = 1 := by
    have h1 : y ⬝ᵥ y = x ⬝ᵥ x :=
      Fintype.sum_equiv e.toEquiv.symm _ _ fun _ ↦ rfl
    exact h1.trans (principalQVec_dotProduct_self hH)
  have hy_eig : H.signlessLapMatrix ℝ *ᵥ y = H.signlessLapSpectralRadius • y := by
    ext z
    rw [← e.reindex_signlessLapMatrix ℝ, Matrix.mulVec, dotProduct]
    have h1 : ∑ b, ((H.signlessLapMatrix ℝ).reindex e e) z b * y b =
        ∑ a, H.signlessLapMatrix ℝ (e.symm z) a * x a := by
      refine Fintype.sum_equiv e.toEquiv.symm _ _ fun b ↦ ?_
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, y]
      rfl
    rw [h1]
    have h2 := congrFun (signlessLapMatrix_mulVec_principalQVec hH) (e.symm z)
    simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, y] using h2
  have hxy : y = x :=
    (existsUnique_pos_unit_QVec hH).unique ⟨hy_pos, hy1, hy_eig⟩
      ⟨principalQVec_pos hH, principalQVec_dotProduct_self hH,
        signlessLapMatrix_mulVec_principalQVec hH⟩
  have hxu : x u = x w := by
    have := congrFun hxy w
    dsimp [y, e, kiteSwapIso] at this
    simpa using this
  rw [normalizedQVec_apply hH u, normalizedQVec_apply hH w]
  change (maxEntry x)⁻¹ * x u = (maxEntry x)⁻¹ * x w
  rw [hxu]

/-- **Remark 2.1**: For the kite graph `P_k · K_s` with `k ≥ 2` and `s ≥ 3`, the smallest entry
of the principal `Q`-eigenvector is attained at the degree-1 vertex `0`, the largest entry is
attained at the attachment vertex `k - 1`, and `γ(P_k · K_s) = U_{k-1}(P_k · K_s)`. -/
theorem kiteGraph_principalRatio_eq {k s : ℕ} (hk : 2 ≤ k) (hs : 3 ≤ s) :
    principalRatio (kiteGraph k s) (kiteGraph_connected (by omega) (by omega)) =
      USeq (kiteGraph k s).signlessLapSpectralRadius (k - 1) := by
  let H := kiteGraph k s
  have hH : H.Connected := kiteGraph_connected (by omega) (by omega)
  have : Nonempty (Fin (k + s - 1)) := hH.nonempty
  have hq_gt : 2 * ((s : ℝ) - 1) < H.signlessLapSpectralRadius :=
    kiteGraph_signlessLapSpectralRadius_gt hk (by omega)
  have hq4 : 4 < H.signlessLapSpectralRadius := by
    have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  let x := normalizedQVec H hH
  let v : Fin k → Fin (k + s - 1) := fun i ↦ ⟨i.val, by omega⟩
  have hp : IsPendantPath H v := by
    rw [isPendantPath_def]
    refine ⟨fun i j h ↦ Fin.ext (by simpa [v] using congrArg Fin.val h), fun i hi ↦ ?_,
      fun _ ↦ ?_, fun i hi0 hi ↦ ?_⟩
    · rw [kiteGraph_adj]
      refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [v] at this; omega,
        Or.inl ⟨by dsimp [v]; omega, by dsimp [v]; omega, Or.inl (by dsimp [v])⟩⟩
    · exact kiteGraph_degree_zero hk (by omega)
    · exact kiteGraph_degree_internal (by omega) hi0 hi
  have hU_mono : ∀ a b : ℕ, a ≤ b → USeq H.signlessLapSpectralRadius a ≤
      USeq H.signlessLapSpectralRadius b := by
    intro a b hab
    induction b with
    | zero =>
        have ha0 : a = 0 := by omega
        rw [ha0]
    | succ b ih =>
        rcases Nat.eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact (ih (by omega)).trans (USeq_lt_succ hq4 b).le
  -- Step 1: Along the pendant path 0..k-1, entries increase
  have hpath_le : ∀ i : Fin (k + s - 1), i.val ≤ k - 1 → x i ≤ x ⟨k - 1, by omega⟩ := by
    intro i hi
    have h1 : x (v ⟨i.val, by omega⟩) =
        USeq H.signlessLapSpectralRadius i.val * x (v ⟨0, by omega⟩) :=
      pendantPath_entry_eq hH hq4 hp i.val (by omega)
    have h2 : x (v ⟨k - 1, by omega⟩) =
        USeq H.signlessLapSpectralRadius (k - 1) * x (v ⟨0, by omega⟩) :=
      pendantPath_entry_eq hH hq4 hp (k - 1) (by omega)
    have hi_eq : v ⟨i.val, by omega⟩ = i := rfl
    rw [← hi_eq]
    change x (v ⟨i.val, by omega⟩) ≤ x (v ⟨k - 1, by omega⟩)
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (hU_mono i.val (k - 1) hi) (normalizedQVec_pos hH _).le
  have hpath_ge : ∀ i : Fin (k + s - 1), i.val ≤ k - 1 → x ⟨0, by omega⟩ ≤ x i := by
    intro i hi
    have h1 : x (v ⟨i.val, by omega⟩) =
        USeq H.signlessLapSpectralRadius i.val * x (v ⟨0, by omega⟩) :=
      pendantPath_entry_eq hH hq4 hp i.val (by omega)
    have h0 : x (v ⟨0, by omega⟩) =
        USeq H.signlessLapSpectralRadius 0 * x (v ⟨0, by omega⟩) :=
      pendantPath_entry_eq hH hq4 hp 0 (by omega)
    have hi_eq : v ⟨i.val, by omega⟩ = i := rfl
    rw [← hi_eq]
    change x (v ⟨0, by omega⟩) ≤ x (v ⟨i.val, by omega⟩)
    rw [h0, h1]
    exact mul_le_mul_of_nonneg_right (hU_mono 0 i.val (Nat.zero_le _)) (normalizedQVec_pos hH _).le
  -- Step 2: Compare clique vertex w₀ = ⟨k, _⟩ with attachment vertex a = ⟨k - 1, _⟩
  let a : Fin (k + s - 1) := ⟨k - 1, by omega⟩
  let w₀ : Fin (k + s - 1) := ⟨k, by omega⟩
  have hclique_eq : ∀ u : Fin (k + s - 1), k ≤ u.val → x u = x w₀ := fun u hu ↦
    kiteGraph_clique_entries_eq (by omega) (by omega) hu (le_refl k)
  have hcard_clique : (Finset.univ.filter fun u : Fin (k + s - 1) ↦ k ≤ u.val).card = s - 1 := by
    have hbij : (Finset.univ.filter fun u : Fin (k + s - 1) ↦ k ≤ u.val).card =
        (Finset.Ico k (k + s - 1)).card := by
      refine Finset.card_bij (fun u _ ↦ u.val) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact Finset.mem_Ico.mpr ⟨hu, u.isLt⟩
      · intro b hb
        rw [Finset.mem_Ico] at hb
        exact ⟨⟨b, hb.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hb.1,
          rfl⟩
    rw [hbij, Nat.card_Ico]; omega
  have heig_a : H.signlessLapSpectralRadius * x a =
      (s : ℝ) * x a + x ⟨k - 2, by omega⟩ + ((s : ℝ) - 1) * x w₀ := by
    have h := normalizedQVec_eig_eq hH a
    rw [kiteGraph_degree_attach hk (by omega)] at h
    have hnb : H.neighborFinset a =
        insert ⟨k - 2, by omega⟩ (Finset.univ.filter fun u : Fin (k + s - 1) ↦ k ≤ u.val) := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_filter,
        Finset.mem_univ, true_and, H, kiteGraph_adj, ne_eq, Fin.ext_iff, a]
      omega
    have hnotmem : (⟨k - 2, by omega⟩ : Fin (k + s - 1)) ∉
        Finset.univ.filter (fun u : Fin (k + s - 1) ↦ k ≤ u.val) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hsum_c : ∑ u ∈ Finset.univ.filter (fun u : Fin (k + s - 1) ↦ k ≤ u.val), x u =
        ((s : ℝ) - 1) * x w₀ := by
      rw [Finset.sum_congr rfl (fun u hu ↦ hclique_eq u (by simpa using hu)), Finset.sum_const,
        hcard_clique, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hnb, Finset.sum_insert hnotmem, hsum_c] at h
    linarith
  have heig_w : H.signlessLapSpectralRadius * x w₀ =
      (2 * (s : ℝ) - 3) * x w₀ + x a := by
    have h := normalizedQVec_eig_eq hH w₀
    rw [kiteGraph_degree_clique (by omega) (le_refl k) (by omega)] at h
    have hnb : H.neighborFinset w₀ =
        insert a ((Finset.univ.filter fun u : Fin (k + s - 1) ↦ k ≤ u.val).erase w₀) := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_filter, Finset.mem_univ, true_and, H, kiteGraph_adj, ne_eq, Fin.ext_iff, a, w₀]
      omega
    have hnotmem : a ∉ (Finset.univ.filter fun u : Fin (k + s - 1) ↦ k ≤ u.val).erase w₀ := by
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, a]
      omega
    have hcard_c : ((Finset.univ.filter fun u : Fin (k + s - 1) ↦ k ≤ u.val).erase w₀).card =
        s - 2 := by
      rw [Finset.card_erase_of_mem (by simp [w₀]), hcard_clique]; omega
    have hsum_c : ∑ u ∈ (Finset.univ.filter fun u : Fin (k + s - 1) ↦ k ≤ u.val).erase w₀, x u =
        ((s : ℝ) - 2) * x w₀ := by
      rw [Finset.sum_congr rfl (fun u hu ↦
          hclique_eq u (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2),
        Finset.sum_const, hcard_c, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [hnb, Finset.sum_insert hnotmem, hsum_c, Nat.cast_sub (by omega), Nat.cast_one] at h
    linarith
  have hxw_lt_xa : x w₀ < x a := by
    have hdiff : (H.signlessLapSpectralRadius - (s : ℝ) + 1) * (x a - x w₀) =
        x ⟨k - 2, by omega⟩ + x w₀ := by linarith
    have hpos_coef : 0 < H.signlessLapSpectralRadius - (s : ℝ) + 1 := by
      have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    have hpos_rhs : 0 < x ⟨k - 2, by omega⟩ + x w₀ :=
      add_pos (normalizedQVec_pos hH _) (normalizedQVec_pos hH _)
    nlinarith
  -- Step 3: x a = 1 (attains maxEntry)
  have hmax_a : x a = 1 := by
    obtain ⟨u, hu⟩ := exists_eq_maxEntry x
    have hxu1 : x u = 1 := hu.trans (maxEntry_normalizedQVec hH)
    have hle : x u ≤ x a := by
      by_cases huk : u.val ≤ k - 1
      · exact hpath_le u huk
      · rw [hclique_eq u (by omega)]; exact hxw_lt_xa.le
    exact le_antisymm (normalizedQVec_le_one hH a) (hxu1 ▸ hle)
  -- Step 4: q < 2 * s, hence x 0 < x w₀, so x 0 attains minEntry
  have hq_lt : H.signlessLapSpectralRadius < 2 * (s : ℝ) := by
    have hx_km2_lt : x ⟨k - 2, by omega⟩ < x a := by
      have := pendantPath_entry_strictMono hH hq4 hp (i := k - 2) (by omega)
      simpa [v, a, show k - 2 + 1 = k - 1 by omega] using this
    have hs_pos : (0 : ℝ) < (s : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    rw [hmax_a] at heig_a hx_km2_lt hxw_lt_xa
    nlinarith
  have hx0_lt_xw : x ⟨0, by omega⟩ < x w₀ := by
    have hU_ge : 3 < USeq H.signlessLapSpectralRadius (k - 1) := by
      have h1 : USeq H.signlessLapSpectralRadius 1 ≤ USeq H.signlessLapSpectralRadius (k - 1) :=
        hU_mono 1 (k - 1) (by omega)
      rw [USeq_one hq4] at h1
      linarith
    have ha_eq : x a = USeq H.signlessLapSpectralRadius (k - 1) * x ⟨0, by omega⟩ :=
      pendantPath_entry_eq hH hq4 hp (k - 1) (by omega)
    have hw_eq : (H.signlessLapSpectralRadius - (2 * (s : ℝ) - 3)) * x w₀ = x a := by linarith
    have hcoef_lt : H.signlessLapSpectralRadius - (2 * (s : ℝ) - 3) < 3 := by linarith
    have hcoef_pos : 0 < H.signlessLapSpectralRadius - (2 * (s : ℝ) - 3) := by linarith
    have hx0_pos : 0 < x ⟨0, by omega⟩ := normalizedQVec_pos hH _
    have hxw_pos : 0 < x w₀ := normalizedQVec_pos hH _
    nlinarith
  -- Step 5: minEntry x = x 0, so γ(H) = (x 0)⁻¹ = U_{k-1}(H)
  have hmin0 : x ⟨0, by omega⟩ = @minEntry _ _ hH.nonempty x := by
    apply le_antisymm
    · refine le_minEntry fun u ↦ ?_
      by_cases huk : u.val ≤ k - 1
      · exact hpath_ge u huk
      · rw [hclique_eq u (by omega)]; exact hx0_lt_xw.le
    · exact minEntry_le x ⟨0, by omega⟩
  rw [principalRatio_eq_inv_minEntry_normalizedQVec hH, ← hmin0]
  have ha_eq : x a = USeq H.signlessLapSpectralRadius (k - 1) * x ⟨0, by omega⟩ :=
    pendantPath_entry_eq hH hq4 hp (k - 1) (by omega)
  rw [hmax_a] at ha_eq
  have hx0_pos : 0 < x ⟨0, by omega⟩ := normalizedQVec_pos hH _
  field_simp [hx0_pos.ne']
  linarith

end KiteRatio

/-! ### 4. Lemma 2.2 (`lem:bound-Ui`) -/

section BoundUi

/-- Stepwise bounds for the ratio `USeq q i / USeq q (i - 1)` when `q > 4` and `i ≥ 2`:
`q - 2 - (q - 3)⁻¹ < USeq q i / USeq q (i - 1) < q - 2 - q⁻¹`. -/
theorem lem_bound_Ui_ratio {q : ℝ} (hq : 4 < q) {i : ℕ} (hi : 2 ≤ i) :
    q - 2 - (q - 3)⁻¹ < USeq q i / USeq q (i - 1) ∧
      USeq q i / USeq q (i - 1) < q - 2 - q⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  induction m with
  | zero =>
      simp only [Nat.zero_add, show 2 - 1 = 1 from rfl]
      rw [USeq_succ_succ hq 0, USeq_zero hq, USeq_one hq]
      have hq1 : 0 < q - 1 := by linarith
      have hq3 : 0 < q - 3 := by linarith
      have hrat : ((q - 2) * (q - 1) - 1) / (q - 1) = q - 2 - (q - 1)⁻¹ := by
        field_simp [hq1.ne']
      rw [hrat]
      have h1 : (q - 1)⁻¹ < (q - 3)⁻¹ := inv_strictAnti₀ hq3 (by linarith)
      have h2 : q⁻¹ < (q - 1)⁻¹ := inv_strictAnti₀ hq1 (by linarith)
      constructor <;> linarith
  | succ m ih =>
      have ⟨hl, hu⟩ := ih (by omega)
      simp only [show m + 1 + 2 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega] at hl hu ⊢
      have hU2_pos : 0 < USeq q (m + 2) := USeq_pos hq (m + 2)
      have hU1_pos : 0 < USeq q (m + 1) := USeq_pos hq (m + 1)
      have hrat : USeq q (m + 3) / USeq q (m + 2) =
          q - 2 - (USeq q (m + 2) / USeq q (m + 1))⁻¹ := by
        rw [show m + 3 = (m + 1) + 2 by omega, USeq_succ_succ hq (m + 1), sub_div,
          mul_div_cancel_right₀ _ hU2_pos.ne', inv_div]
      rw [hrat]
      have hq3 : 0 < q - 3 := by linarith
      have hlow : q - 3 < q - 2 - (q - 3)⁻¹ := by
        have : (q - 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith
      have hhigh : q - 2 - q⁻¹ < q := by
        have : 0 < q⁻¹ := inv_pos.mpr (by linarith)
        linarith
      have hinv1 : (USeq q (m + 2) / USeq q (m + 1))⁻¹ < (q - 3)⁻¹ :=
        inv_strictAnti₀ hq3 (lt_trans hlow hl)
      have hinv2 : q⁻¹ < (USeq q (m + 2) / USeq q (m + 1))⁻¹ :=
        inv_strictAnti₀ (div_pos hU2_pos hU1_pos) (lt_trans hu hhigh)
      constructor <;> linarith

/-- **Lemma 2.2 (`lem:bound-Ui`)**: For `j ≥ 2` and `q > 4`,
`(q - 1) * (q - 2 - (q - 3)⁻¹)^(j - 2) ≤ U_{j-1}(q) ≤ (q - 1) * (q - 2 - q⁻¹)^(j - 2)`. -/
theorem lem_bound_Ui {q : ℝ} (hq : 4 < q) {j : ℕ} (hj : 2 ≤ j) :
    (q - 1) * (q - 2 - (q - 3)⁻¹) ^ (j - 2) ≤ USeq q (j - 1) ∧
      USeq q (j - 1) ≤ (q - 1) * (q - 2 - q⁻¹) ^ (j - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  induction m with
  | zero =>
      simp [USeq_one hq]
  | succ m ih =>
      have ⟨hl, hu⟩ := ih (by omega)
      simp only [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega,
        show m + 1 + 2 - 2 = m + 1 by omega, show m + 1 + 2 - 1 = m + 2 by omega] at hl hu ⊢
      have ⟨hrl, hru⟩ := lem_bound_Ui_ratio hq (i := m + 2) (by omega)
      simp only [show m + 2 - 1 = m + 1 by omega] at hrl hru
      have hU_pos : 0 < USeq q (m + 1) := USeq_pos hq (m + 1)
      have hbase_pos : 0 < q - 2 - (q - 3)⁻¹ := by
        have : (q - 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith
      have hbase2_pos : 0 < q - 2 - q⁻¹ := by
        have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith
      have hmul1 : (q - 2 - (q - 3)⁻¹) * USeq q (m + 1) < USeq q (m + 2) :=
        (lt_div_iff₀ hU_pos).mp hrl
      have hmul2 : USeq q (m + 2) < (q - 2 - q⁻¹) * USeq q (m + 1) :=
        (div_lt_iff₀ hU_pos).mp hru
      constructor
      · calc (q - 1) * (q - 2 - (q - 3)⁻¹) ^ (m + 1)
            = (q - 2 - (q - 3)⁻¹) * ((q - 1) * (q - 2 - (q - 3)⁻¹) ^ m) := by ring
          _ ≤ (q - 2 - (q - 3)⁻¹) * USeq q (m + 1) :=
              mul_le_mul_of_nonneg_left hl hbase_pos.le
          _ ≤ USeq q (m + 2) := hmul1.le
      · calc USeq q (m + 2)
            ≤ (q - 2 - q⁻¹) * USeq q (m + 1) := hmul2.le
          _ ≤ (q - 2 - q⁻¹) * ((q - 1) * (q - 2 - q⁻¹) ^ m) :=
              mul_le_mul_of_nonneg_left hu hbase2_pos.le
          _ = (q - 1) * (q - 2 - q⁻¹) ^ (m + 1) := by ring

/-- Strict version of Lemma 2.2 (`lem:bound-Ui`) for `j ≥ 3` and `q > 4`. -/
theorem lem_bound_Ui_strict {q : ℝ} (hq : 4 < q) {j : ℕ} (hj : 3 ≤ j) :
    (q - 1) * (q - 2 - (q - 3)⁻¹) ^ (j - 2) < USeq q (j - 1) ∧
      USeq q (j - 1) < (q - 1) * (q - 2 - q⁻¹) ^ (j - 2) := by
  have ⟨hl, hu⟩ := lem_bound_Ui hq (j := j - 1) (by omega)
  have ⟨hrl, hru⟩ := lem_bound_Ui_ratio hq (i := j - 1) (by omega)
  have hU_pos : 0 < USeq q (j - 2) := USeq_pos hq (j - 2)
  have hbase_pos : 0 < q - 2 - (q - 3)⁻¹ := by
    have : (q - 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hbase2_pos : 0 < q - 2 - q⁻¹ := by
    have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hj1 : j - 1 - 1 = j - 2 := by omega
  have hj2 : j - 1 - 2 = j - 3 := by omega
  have hj3 : j - 2 = (j - 3) + 1 := by omega
  rw [hj1] at hrl hru hl hu
  rw [hj2] at hl hu
  have hmul1 : (q - 2 - (q - 3)⁻¹) * USeq q (j - 2) < USeq q (j - 1) :=
    (lt_div_iff₀ hU_pos).mp hrl
  have hmul2 : USeq q (j - 1) < (q - 2 - q⁻¹) * USeq q (j - 2) :=
    (div_lt_iff₀ hU_pos).mp hru
  constructor
  · calc (q - 1) * (q - 2 - (q - 3)⁻¹) ^ (j - 2)
        = (q - 2 - (q - 3)⁻¹) * ((q - 1) * (q - 2 - (q - 3)⁻¹) ^ (j - 3)) := by rw [hj3]; ring
      _ ≤ (q - 2 - (q - 3)⁻¹) * USeq q (j - 2) := mul_le_mul_of_nonneg_left hl hbase_pos.le
      _ < USeq q (j - 1) := hmul1
  · calc USeq q (j - 1)
        < (q - 2 - q⁻¹) * USeq q (j - 2) := hmul2
      _ ≤ (q - 2 - q⁻¹) * ((q - 1) * (q - 2 - q⁻¹) ^ (j - 3)) :=
          mul_le_mul_of_nonneg_left hu hbase2_pos.le
      _ = (q - 1) * (q - 2 - q⁻¹) ^ (j - 2) := by rw [hj3]; ring

end BoundUi

/-! ### 5. Section 3 Remark: `q_1(G) > 4` for Extremal Graphs -/

section SpectralRadiusGtFour

/-- If a connected graph `G` on `n ≥ 5` vertices has a vertex of degree at least `3`, then
`4 < G.signlessLapSpectralRadius`. -/
theorem signlessLapSpectralRadius_gt_four_of_degree_ge_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 5 ≤ Fintype.card V) {v : V} (hv : 3 ≤ G.degree v) :
    4 < G.signlessLapSpectralRadius := by
  classical
  let S : Finset V := insert v (G.neighborFinset v)
  let c : V → ℝ := fun u ↦ if u = v then (G.degree v : ℝ) else if G.Adj v u then 1 else 0
  have hd : (3 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hv
  have hv_not_nb : v ∉ G.neighborFinset v := SimpleGraph.notMem_neighborFinset_self G v
  have hdot : c ⬝ᵥ c = (G.degree v : ℝ) ^ 2 + (G.degree v : ℝ) := by
    have hterm : ∀ u : V, c u * c u =
        (if u = v then (G.degree v : ℝ) ^ 2 else 0) + (if u ∈ G.neighborFinset v then 1 else 0) :=
      by
      intro u
      by_cases huv : u = v
      · subst huv
        simp [c, hv_not_nb, sq]
      · by_cases hadj : G.Adj v u
        · have hm : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr hadj
          simp [c, huv, hadj, hm]
        · have hm : u ∉ G.neighborFinset v := by simpa [SimpleGraph.mem_neighborFinset] using hadj
          simp [c, huv, hadj, hm]
    simp only [dotProduct, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      SimpleGraph.card_neighborFinset_eq_degree]
  have hstar_sum :
      (∑ i : V, ∑ j : V, if G.Adj i j then (c i + c j) ^ 2 else 0) =
        2 * (G.degree v : ℝ) * ((G.degree v : ℝ) + 1) ^ 2 +
          ∑ i ∈ Finset.univ.erase v, ∑ j ∈ Finset.univ.erase v,
            if G.Adj i j then (c i + c j) ^ 2 else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hrow_v : (∑ j : V, if G.Adj v j then (c v + c j) ^ 2 else 0) =
        (G.degree v : ℝ) * ((G.degree v : ℝ) + 1) ^ 2 := by
      have hterm : ∀ j : V, (if G.Adj v j then (c v + c j) ^ 2 else 0) =
          if j ∈ G.neighborFinset v then ((G.degree v : ℝ) + 1) ^ 2 else 0 := by
        intro j
        by_cases hadj : G.Adj v j
        · have hne : j ≠ v := hadj.ne'
          have hm : j ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v j).mpr hadj
          simp [c, hadj, hne, hm]
        · have hm : j ∉ G.neighborFinset v := by simpa [SimpleGraph.mem_neighborFinset] using hadj
          simp [hadj, hm]
      simp only [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
        Finset.univ_inter, SimpleGraph.card_neighborFinset_eq_degree, mul_zero, add_zero]
    have hcol_v : ∀ i ∈ Finset.univ.erase v,
        (∑ j : V, if G.Adj i j then (c i + c j) ^ 2 else 0) =
          (if i ∈ G.neighborFinset v then ((G.degree v : ℝ) + 1) ^ 2 else 0) +
            ∑ j ∈ Finset.univ.erase v, if G.Adj i j then (c i + c j) ^ 2 else 0 := by
      intro i hi
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      congr 1
      have hne : i ≠ v := (Finset.mem_erase.mp hi).1
      by_cases hadj : G.Adj i v
      · have hm : i ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v i).mpr hadj.symm
        simp only [c, hadj, hadj.symm, hne, hm, ↓reduceIte]
        ring
      · have hm : i ∉ G.neighborFinset v := by
          simpa [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm] using hadj
        simp [hadj, hm]
    rw [hrow_v, Finset.sum_congr rfl hcol_v, Finset.sum_add_distrib]
    have hcol_sum : (∑ i ∈ Finset.univ.erase v,
        if i ∈ G.neighborFinset v then ((G.degree v : ℝ) + 1) ^ 2 else 0) =
        (G.degree v : ℝ) * ((G.degree v : ℝ) + 1) ^ 2 := by
      have hfilt : (Finset.univ.erase v).filter (fun i ↦ i ∈ G.neighborFinset v) =
          G.neighborFinset v := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          SimpleGraph.mem_neighborFinset]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩
      simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hfilt,
        SimpleGraph.card_neighborFinset_eq_degree, mul_zero, add_zero]
    rw [hcol_sum]
    ring
  let R : ℝ := ∑ i ∈ Finset.univ.erase v, ∑ j ∈ Finset.univ.erase v,
    if G.Adj i j then (c i + c j) ^ 2 else 0
  have hQ_eq : c ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ c) =
      (G.degree v : ℝ) * ((G.degree v : ℝ) + 1) ^ 2 + R / 2 := by
    rw [G.dotProduct_signlessLapMatrix_mulVec, hstar_sum]
    ring
  have hray := G.signlessLapSpectralRadius_dotProduct_mulVec_le c
  rw [hQ_eq, hdot] at hray
  have hrem_nonneg : 0 ≤ R :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> positivity
  by_cases hd4 : 4 ≤ G.degree v
  · have hd4' : (4 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hd4
    nlinarith
  · have hd3 : G.degree v = 3 := by omega
    have hS_card : S.card = 4 := by
      rw [Finset.card_insert_of_notMem hv_not_nb, SimpleGraph.card_neighborFinset_eq_degree, hd3]
    have hex_out : ∃ w : V, w ∉ S := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ ⊆ S := fun u _ ↦ hall u
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, hS_card] at this
      omega
    obtain ⟨w, hw_notS⟩ := hex_out
    obtain ⟨p⟩ := hG v w
    have hex_edge : ∃ u z : V, u ∈ G.neighborFinset v ∧ z ∉ S ∧ G.Adj u z := by
      have hvS : v ∈ S := Finset.mem_insert_self v _
      suffices ∀ {a b : V} (q : G.Walk a b), a ∈ S → b ∉ S →
          ∃ u z : V, u ∈ S ∧ z ∉ S ∧ G.Adj u z by
        obtain ⟨u, z, huS, hzS, huz⟩ := this p hvS hw_notS
        rcases Finset.mem_insert.mp huS with hu_eq | hu_nb
        · rw [hu_eq] at huz
          exact absurd (Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G v z).mpr huz))
            hzS
        · exact ⟨u, z, hu_nb, hzS, huz⟩
      intro a b q
      induction q with
      | nil => intro ha hna; exact absurd ha hna
      | @cons a c b hac q ih =>
          intro ha hnb
          by_cases hc : c ∈ S
          · exact ih hc hnb
          · exact ⟨a, c, ha, hc, hac⟩
    obtain ⟨u, z, hu_nb, hz_notS, huz⟩ := hex_edge
    have hu_adj : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu_nb
    have hu_ne : u ≠ v := hu_adj.ne'
    have hz_ne : z ≠ v := fun h ↦ hz_notS (h ▸ Finset.mem_insert_self v _)
    have hcu : c u = 1 := by simp [c, hu_ne, hu_adj]
    have hcz : c z = 0 := by
      have hnadj : ¬ G.Adj v z := fun h ↦
        hz_notS (Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G v z).mpr h))
      simp [c, hz_ne, hnadj]
    have hrem_pos : 0 < R := by
      have hterm_pos : (0 : ℝ) < (c u + c z) ^ 2 := by rw [hcu, hcz]; norm_num
      have hinner : (c u + c z) ^ 2 ≤ ∑ j ∈ Finset.univ.erase v,
          if G.Adj u j then (c u + c j) ^ 2 else 0 := by
        have hmem_z : z ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hz_ne, Finset.mem_univ z⟩
        have := Finset.single_le_sum (f := fun j ↦ if G.Adj u j then (c u + c j) ^ 2 else 0)
          (fun j _ ↦ by split_ifs <;> positivity) hmem_z
        simpa [huz] using this
      have houter : (∑ j ∈ Finset.univ.erase v, if G.Adj u j then (c u + c j) ^ 2 else 0) ≤ R := by
        have hmem_u : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ u⟩
        exact Finset.single_le_sum
          (f := fun i ↦ ∑ j ∈ Finset.univ.erase v, if G.Adj i j then (c i + c j) ^ 2 else 0)
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity) hmem_u
      linarith
    have h48 : (G.degree v : ℝ) * ((G.degree v : ℝ) + 1) ^ 2 = 48 := by rw [hd3]; norm_num
    have h12 : (G.degree v : ℝ) ^ 2 + (G.degree v : ℝ) = 12 := by rw [hd3]; norm_num
    rw [h48, h12] at hray
    linarith

/-- If a connected graph `G` on `n` vertices has maximum degree `≤ 2` and `q_1(G) ≤ 4`, then
`principalRatio G hG ≤ 2 * n`. -/
theorem principalRatio_le_two_mul_card_of_deg_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hdeg : ∀ v : V, G.degree v ≤ 2) (hq : G.signlessLapSpectralRadius ≤ 4) :
    principalRatio G hG ≤ 2 * (Fintype.card V : ℝ) := by
  classical
  have : Nonempty V := hG.nonempty
  let x := normalizedQVec G hG
  obtain ⟨u, hu⟩ := exists_eq_minEntry x
  obtain ⟨w, hw⟩ := exists_eq_maxEntry x
  obtain ⟨k, hk, v, hv, hv0, hvlast⟩ := exists_isShortestPath hG u w
  have ⟨hinj, hadj, _⟩ := (isShortestPath_def G v).mp hv
  have hk_le : k ≤ Fintype.card V := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective v hinj
  have hxw1 : x (v ⟨k - 1, by omega⟩) = 1 := by
    rw [hvlast, hw, maxEntry_normalizedQVec hG]
  have hstep_bound : ∀ (i : ℕ) (hi : i < k),
      x (v ⟨i, hi⟩) ≤ (2 * (i : ℝ) + 1) * x (v ⟨0, hk⟩) ∧
        (∀ hi1 : i + 1 < k, x (v ⟨i + 1, hi1⟩) - x (v ⟨i, hi⟩) ≤ 2 * x (v ⟨0, hk⟩)) := by
    intro i
    induction i with
    | zero =>
        intro _
        refine ⟨by simp, fun hi1 ↦ ?_⟩
        have h0 := eig_ineq_path_zero hG (hadj 0 hi1)
        have hx0 : 0 < x (v ⟨0, hk⟩) := normalizedQVec_pos hG _
        nlinarith
    | succ i ih =>
        intro hi
        have ⟨hprev_le, hprev_diff⟩ := ih (by omega)
        have hd_prev := hprev_diff hi
        refine ⟨by push_cast; linarith, fun hi1 ↦ ?_⟩
        have hne : v ⟨i, by omega⟩ ≠ v ⟨i + 2, hi1⟩ := fun h ↦ by
          have := congrArg Fin.val (hinj h); dsimp at this; omega
        have hdeg_ge : 2 ≤ G.degree (v ⟨i + 1, hi⟩) := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hsub : ({v ⟨i, by omega⟩, v ⟨i + 2, hi1⟩} : Finset V) ⊆
              G.neighborFinset (v ⟨i + 1, hi⟩) := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact (SimpleGraph.mem_neighborFinset G _ _).mpr (hadj i hi).symm
            · exact (SimpleGraph.mem_neighborFinset G _ _).mpr (hadj (i + 1) hi1)
          calc 2 = ({v ⟨i, by omega⟩, v ⟨i + 2, hi1⟩} : Finset V).card :=
                (Finset.card_pair hne).symm
            _ ≤ (G.neighborFinset (v ⟨i + 1, hi⟩)).card := Finset.card_le_card hsub
        have hdeg_eq : G.degree (v ⟨i + 1, hi⟩) = 2 := le_antisymm (hdeg _) hdeg_ge
        have heq := eig_eq_deg_two hG (hadj i hi).symm (hadj (i + 1) hi1) hne hdeg_eq
        have hxi_pos : 0 < x (v ⟨i + 1, hi⟩) := normalizedQVec_pos hG _
        nlinarith
  have hlast := (hstep_bound (k - 1) (by omega)).1
  rw [hxw1] at hlast
  rw [principalRatio_eq_inv_minEntry_normalizedQVec hG, ← hu, ← hv0]
  have hx0_pos : 0 < x (v ⟨0, hk⟩) := normalizedQVec_pos hG _
  have hk_real : (2 * ((k - 1 : ℕ) : ℝ) + 1) ≤ 2 * (Fintype.card V : ℝ) := by
    have h1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub hk, Nat.cast_one]; ring
    have h2 : (k : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hk_le
    linarith
  rw [inv_le_iff_one_le_mul₀ hx0_pos]
  nlinarith

private lemma two_mul_add_six_lt_five_mul_three_pow (m : ℕ) :
    2 * ((m + 6 : ℕ) : ℝ) < 5 * (3 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      push_cast at ih ⊢
      rw [pow_succ]
      nlinarith [pow_pos (show (0 : ℝ) < 3 by norm_num) (m + 1)]

/-- **Section 3 remark**: For `n ≥ 6`, any connected graph `G` on `Fin n` maximizing the signless
Laplacian principal ratio satisfies `4 < G.signlessLapSpectralRadius`. -/
theorem extremal_q_gt_four {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) :
    4 < G.signlessLapSpectralRadius := by
  by_contra hq_le
  push Not at hq_le
  have hdeg_le : ∀ v : Fin n, G.degree v ≤ 2 := by
    intro v
    by_contra hgt
    push Not at hgt
    have := signlessLapSpectralRadius_gt_four_of_degree_ge_three hG (v := v)
      (by simp [Fintype.card_fin]; omega) (by omega)
    linarith
  have hG_le : principalRatio G hG ≤ 2 * (n : ℝ) := by
    simpa [Fintype.card_fin] using principalRatio_le_two_mul_card_of_deg_le_two hG hdeg_le hq_le
  let H₀ := kiteGraph (n - 3) 4
  have hH₀ : H₀.Connected := kiteGraph_connected (by omega) (by omega)
  have hdim : (n - 3) + 4 - 1 = n := by omega
  let e : Fin ((n - 3) + 4 - 1) ≃ Fin n := finCongr hdim
  let H : SimpleGraph (Fin n) := SimpleGraph.map e.toEmbedding H₀
  let hiso : H₀ ≃g H :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp only [H, SimpleGraph.map_adj, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨a', b', hab, ha, hb⟩
          rw [← e.injective ha, ← e.injective hb]
          exact hab
        · intro hab
          exact ⟨a, b, hab, rfl, rfl⟩ }
  have hH_conn : H.Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact ⟨fun u v ↦ by
      obtain ⟨w⟩ := hH₀ (e.symm u) (e.symm v)
      have h1 : H.Reachable (hiso (e.symm u)) (hiso (e.symm v)) := w.map hiso.toHom |>.reachable
      have heu : hiso (e.symm u) = u := e.apply_symm_apply u
      have hev : hiso (e.symm v) = v := e.apply_symm_apply v
      rwa [heu, hev] at h1⟩
  have hratio_H : principalRatio H hH_conn = USeq H₀.signlessLapSpectralRadius (n - 4) := by
    rw [← Iso.principalRatio_eq hH₀ hH_conn hiso]
    exact kiteGraph_principalRatio_eq (by omega) (by omega)
  have hqH : 6 < H₀.signlessLapSpectralRadius := by
    have := kiteGraph_signlessLapSpectralRadius_gt (r := n - 3) (s := 4) (by omega) (by omega)
    norm_num at this
    exact this
  have hU_ge : 5 * (3 : ℝ) ^ (n - 5) ≤ USeq H₀.signlessLapSpectralRadius (n - 4) := by
    have hbd := (lem_bound_Ui (lt_trans (by norm_num) hqH) (j := n - 3) (by omega)).1
    have hj1 : n - 3 - 1 = n - 4 := by omega
    have hj2 : n - 3 - 2 = n - 5 := by omega
    rw [hj1, hj2] at hbd
    have hbase : (3 : ℝ) ≤ H₀.signlessLapSpectralRadius - 2 - (H₀.signlessLapSpectralRadius - 3)⁻¹
        := by
      have : (H₀.signlessLapSpectralRadius - 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    calc 5 * (3 : ℝ) ^ (n - 5)
        ≤ (H₀.signlessLapSpectralRadius - 1) *
            (H₀.signlessLapSpectralRadius - 2 - (H₀.signlessLapSpectralRadius - 3)⁻¹) ^ (n - 5) :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) hbase _) (by positivity)
            (by linarith)
      _ ≤ USeq H₀.signlessLapSpectralRadius (n - 4) := hbd
  have hexp : 2 * (n : ℝ) < 5 * (3 : ℝ) ^ (n - 5) := by
    have h1 := two_mul_add_six_lt_five_mul_three_pow (n - 6)
    have h2 : n - 6 + 6 = n := by omega
    have h3 : n - 6 + 1 = n - 5 := by omega
    rwa [h2, h3] at h1
  have hle := (isMaxPrincipalRatio_def G hG).mp hmax H hH_conn
  linarith

end SpectralRadiusGtFour

end Papers.arxiv_2204_04650
