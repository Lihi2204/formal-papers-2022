module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seamus P. Albion, "Universal characters
   twisted by roots of unity", arXiv:2212.07343, https://arxiv.org/abs/2212.07343, DOI:
   https://doi.org/10.5802/alco.320. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07343.BlockMinors

/-!
# Runner-Block Entry Reductions and Non-Vanishing Polynomial Helpers for `arXiv:2212.07343v3`

This module formalizes the runner-block entry reductions of Jacobi–Trudi generators under
$\varphi_t$, the induced block-entry formulas for `univOrthogonalMatrix` and
`univOddOrthogonalMatrix`, core equality from runner counts, and the row-dominance /
top-homogeneous-degree machinery used to prove non-vanishing of worked factorization examples in
Seamus P. Albion, *Universal characters twisted by roots of unity*, `arXiv:2212.07343v3`
(Algebr. Comb. 6 (2023), no. 6, 1653–1676), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_07343.bot_runnerSortPerm_block_offset_val`: exact position of block
  entries in `(⊥ : YoungDiagram).runnerSortPerm t (n * t)`.
- `Papers.arxiv_2212_07343.frobeniusSplit_hsymmZ_block_diff`,
  `Papers.arxiv_2212_07343.frobeniusSplit_hsymmZ_block_sum`,
  `Papers.arxiv_2212_07343.frobeniusSplit_hsymmZ_block_sum_zero`,
  `Papers.arxiv_2212_07343.frobeniusSplit_hsymmZ_block_sum_one`: action of $\varphi_t$ on
  Jacobi–Trudi matrix entries across runner blocks.
- `Papers.arxiv_2212_07343.frobeniusSplit_univOrthogonal_block_entry`,
  `Papers.arxiv_2212_07343.frobeniusSplit_univOddOrthogonal_block_entry`: closed runner-block
  entry formulas for $\mathrm{o}_\lambda$ and $\mathrm{so}_\lambda$.
- `Papers.arxiv_2212_07343.tCore_eq_of_runnerCount_eq`: equality of $t$-cores from matching
  runner counts.
- `Papers.arxiv_2212_07343.IsRowDom`, `Papers.arxiv_2212_07343.IsTopPoly`: top-degree
  leading-monomial tracking for non-vanishing of universal character products.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.07343v3`)

- Section 5.3 (`main.tex:1267–1319`) and Section 5.5 (`main.tex:1466–1492`): entry-level $\varphi_t$
  reductions for `univOrthogonal` and `univOddOrthogonal`.
- Section 5.2 (`main.tex:1164–1253`): non-vanishing specialization helper infrastructure.
-/

public section

namespace Papers.arxiv_2212_07343

open scoped BigOperators Finset
open TauCeti TauCeti.SymmetricFunction YoungDiagram

/-! ### 1. Runner-Block Entry Reductions under $\varphi_t$ -/

section RunnerQuotientEntries
variable {R : Type*} [CommRing R]

private lemma sum_runnerCount_bot_range {t : ℕ} (ht : 1 ≤ t) (n r : ℕ) (hr : r ≤ t) :
    ∑ s ∈ Finset.range r, (⊥ : YoungDiagram).runnerCount t (n * t) s = r * n := by
  calc ∑ s ∈ Finset.range r, (⊥ : YoungDiagram).runnerCount t (n * t) s
      = ∑ _ ∈ Finset.range r, n := Finset.sum_congr rfl fun s hs ↦
        runnerCount_bot_mul ht n ((Finset.mem_range.mp hs).trans_le hr)
    _ = r * n := by simp

/-- Exact column index selected by `(⊥ : YoungDiagram).runnerSortPerm t (n * t)` in block `r`
at offset `ℓ`: `ℓ * t + (t - 1 - r)`. -/
theorem bot_runnerSortPerm_block_offset_val {t : ℕ} (ht : 1 ≤ t) (n : ℕ)
    {r : ℕ} (hr : r < t) {ℓ : ℕ} (hℓ : ℓ < n) (hj : r * n + ℓ < n * t) :
    ((⊥ : YoungDiagram).runnerSortPerm t (n * t) ⟨r * n + ℓ, hj⟩ : ℕ) =
      ℓ * t + (t - 1 - r) := by
  have hbot_col : (⊥ : YoungDiagram).colLen 0 ≤ n * t := by simp
  have hℓ' : ℓ < (⊥ : YoungDiagram).runnerCount t (n * t) r := by rwa [runnerCount_bot_mul ht n hr]
  have hβ := betaNumber_runnerSortPerm_block_offset_eq ht hbot_col hr hℓ'
  have hfin_eq : (⟨(∑ s ∈ Finset.range r, (⊥ : YoungDiagram).runnerCount t (n * t) s) + ℓ, by
        have := sum_runnerCount_le_of_lt ht (⊥ : YoungDiagram) (n * t) r hr
        rw [Finset.sum_range_succ] at this; omega⟩ : Fin (n * t)) = ⟨r * n + ℓ, hj⟩ := by
    ext; simp [sum_runnerCount_bot_range ht n r hr.le]
  rw [hfin_eq, runnerCount_bot_mul ht n hr, macdonaldQuot_bot, betaNumber_def, rowLen_bot,
    zero_add, betaNumber_def, rowLen_bot, zero_add] at hβ
  have hw_lt := ((⊥ : YoungDiagram).runnerSortPerm t (n * t) ⟨r * n + ℓ, hj⟩).isLt
  have h1nt : 1 ≤ n * t := Nat.mul_pos (Nat.pos_of_ne_zero (by omega)) ht
  zify [show ((⊥ : YoungDiagram).runnerSortPerm t (n * t) ⟨r * n + ℓ, hj⟩ : ℕ) ≤ n * t - 1 by
      omega,
    h1nt, show ℓ ≤ n - 1 by omega, show 1 ≤ n by omega, show r ≤ t - 1 by omega, ht] at hβ
  zify [show r ≤ t - 1 by omega, ht]; linarith

private lemma mod_sub_one_eq_of_betaNumber {t : ℕ} {lam : YoungDiagram} {n r i : ℕ}
    (hi : i < n * t) (hmod : lam.betaNumber (n * t) i % t = r) :
    ((lam.rowLen i : ℤ) - (i : ℤ) - 1) % (t : ℤ) = (r : ℤ) := by
  have hb : (lam.rowLen i : ℤ) - (i : ℤ) - 1 = (lam.betaNumber (n * t) i : ℤ) - n * t := by
    rw [betaNumber_def]; omega
  rw [hb, show (lam.betaNumber (n * t) i : ℤ) - n * t =
    (lam.betaNumber (n * t) i : ℤ) + (-(n : ℤ)) * t by ring,
    Int.add_mul_emod_self_right, ← Int.natCast_emod, hmod]

private lemma bot_block_orderEmb_eq {t : ℕ} (ht : 1 ≤ t) (n : ℕ) {r' ℓ : ℕ} (hr' : r' < t)
    (hℓ : ℓ < n) (hj : r' * n + ℓ < n * t) :
    let j : ℕ := (⊥ : YoungDiagram).runnerSortPerm t (n * t) ⟨r' * n + ℓ, hj⟩
    j = ℓ * t + (t - 1 - r') ∧ j < n * t ∧
      (((⊥ : YoungDiagram).rowLen j : ℤ) - (j : ℤ) - 1) % (t : ℤ) = (r' : ℤ) ∧
      ((⊥ : YoungDiagram).runnerIndexSet t (n * t) r').orderEmbOfFin
          (card_runnerIndexSet t ⊥ (n * t) r')
          ⟨ℓ, by rw [runnerCount_bot_mul ht n hr']; exact hℓ⟩ = j := by
  intro j
  have hj_val : j = ℓ * t + (t - 1 - r') := bot_runnerSortPerm_block_offset_val ht n hr' hℓ hj
  have hj_lt : j < n * t := ((⊥ : YoungDiagram).runnerSortPerm t (n * t) ⟨r' * n + ℓ, hj⟩).isLt
  have hord := (runnerSortPerm_block_offset_eq_orderEmbOfFin_of_lt ht (⊥ : YoungDiagram)
    (n * t) r' hr' (by rw [runnerCount_bot_mul ht n hr']; exact hℓ)).symm
  have hfin : (⟨(∑ s ∈ Finset.range r', (⊥ : YoungDiagram).runnerCount t (n * t) s) + ℓ, by
        have := sum_runnerCount_le_of_lt ht (⊥ : YoungDiagram) (n * t) r' hr'
        rw [Finset.sum_range_succ, runnerCount_bot_mul ht n hr'] at this; omega⟩ : Fin (n * t)) =
      ⟨r' * n + ℓ, hj⟩ :=
    Fin.ext (by simp [sum_runnerCount_bot_range ht n r' hr'.le])
  rw [hfin] at hord
  have hmod_bot : (⊥ : YoungDiagram).betaNumber (n * t) j % t = r' := by
    rw [hj_val, betaNumber_def, rowLen_bot, zero_add]
    have h1nt : 1 ≤ n * t := Nat.mul_pos (Nat.pos_of_ne_zero (by omega)) ht
    have hsub : n * t - 1 - (ℓ * t + (t - 1 - r')) = (n - 1 - ℓ) * t + r' := by
      zify [show ℓ * t + (t - 1 - r') ≤ n * t - 1 by rw [← hj_val]; omega, h1nt,
        show ℓ ≤ n - 1 by omega, show 1 ≤ n by omega, show r' ≤ t - 1 by omega, ht]; ring
    rw [hsub, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']
  exact ⟨hj_val, hj_lt, mod_sub_one_eq_of_betaNumber hj_lt hmod_bot, hord⟩

private lemma lam_block_orderEmb_eq {t : ℕ} (ht : 1 ≤ t) {lam : YoungDiagram} {n r k : ℕ}
    (hr : r < t) (hk : k < lam.runnerCount t (n * t) r)
    (hi : (∑ s ∈ Finset.range r, lam.runnerCount t (n * t) s) + k < n * t) :
    let i : ℕ := lam.runnerSortPerm t (n * t)
      ⟨(∑ s ∈ Finset.range r, lam.runnerCount t (n * t) s) + k, hi⟩
    i < n * t ∧ ((lam.rowLen i : ℤ) - (i : ℤ) - 1) % (t : ℤ) = (r : ℤ) ∧
      (lam.runnerIndexSet t (n * t) r).orderEmbOfFin
        (card_runnerIndexSet t lam (n * t) r) ⟨k, hk⟩ = i := by
  intro i
  have hi_lt : i < n * t := (lam.runnerSortPerm t (n * t)
    ⟨(∑ s ∈ Finset.range r, lam.runnerCount t (n * t) s) + k, hi⟩).isLt
  have hmod : lam.betaNumber (n * t) i % t = r := by
    rw [mem_block_iff_mod_eq, Finset.sum_range_succ]; exact ⟨Nat.le_add_right _ _, by dsimp; omega⟩
  exact ⟨hi_lt, mod_sub_one_eq_of_betaNumber hi_lt hmod,
    (runnerSortPerm_block_offset_eq_orderEmbOfFin_of_lt ht lam (n * t) r hr hk).symm⟩

private lemma not_dvd_sub_of_lt {t r r' : ℕ} (hr : r < t) (hr' : r' < t) (hne : r ≠ r') :
    ¬ ((t : ℤ) ∣ (r : ℤ) - (r' : ℤ)) := by
  rintro ⟨q, hq⟩
  rcases lt_trichotomy q 0 with hq0 | rfl | hq0
  · have : (t : ℤ) * q ≤ -(t : ℤ) := by nlinarith
    omega
  · simp at hq; omega
  · have : (t : ℤ) ≤ (t : ℤ) * q := by nlinarith
    omega

private lemma dvd_mod_iff_of_eq_mod {t : ℕ} {a b r r' z : ℤ}
    (ha : a % (t : ℤ) = r) (hb : b % (t : ℤ) = r') :
    ((t : ℤ) ∣ a + b + z) ↔ ((t : ℤ) ∣ r + r' + z) := by
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero,
    show (a + b + z) % (t : ℤ) = ((a % t + b % t) + z) % (t : ℤ) by simp [Int.add_emod],
    show (r + r' + z) % (t : ℤ) = ((r % t + r' % t) + z) % (t : ℤ) by simp [Int.add_emod],
    ha, hb, show r % (t : ℤ) = r by rw [← ha, Int.emod_emod],
    show r' % (t : ℤ) = r' by rw [← hb, Int.emod_emod]]

private lemma dvd_diff_mod_iff_of_eq_mod {t : ℕ} {a b r r' : ℤ}
    (ha : a % (t : ℤ) = r) (hb : b % (t : ℤ) = r') :
    ((t : ℤ) ∣ a - b) ↔ ((t : ℤ) ∣ r - r') := by
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero,
    show (a - b) % (t : ℤ) = (a % t - b % t) % (t : ℤ) by simp [Int.sub_emod],
    show (r - r') % (t : ℤ) = (r % t - r' % t) % (t : ℤ) by simp [Int.sub_emod],
    ha, hb, show r % (t : ℤ) = r by rw [← ha, Int.emod_emod],
    show r' % (t : ℤ) = r' by rw [← hb, Int.emod_emod]]

/-- Under $\varphi_t$, the `+ j` Jacobi–Trudi generator `hsymmZ R ((lam.rowLen i : ℤ) - i + j)`
on block `(r, k)` and empty-diagram block `(r', ℓ)` vanishes unless `r = r'`, in which case it
reduces to `hsymmZ R ((lam.macdonaldQuot t r).rowLen k - k + ℓ + m_r - n)`. -/
theorem frobeniusSplit_hsymmZ_block_diff {t : ℕ} (ht : 1 ≤ t) {lam : YoungDiagram} {n : ℕ}
    (hn : lam.colLen 0 ≤ n * t) {r r' k ℓ : ℕ} (hr : r < t) (hr' : r' < t)
    (hk : k < lam.runnerCount t (n * t) r) (hℓ : ℓ < n)
    (hi : (∑ s ∈ Finset.range r, lam.runnerCount t (n * t) s) + k < n * t)
    (hj : r' * n + ℓ < n * t) :
    let i : ℕ := lam.runnerSortPerm t (n * t)
      ⟨(∑ s ∈ Finset.range r, lam.runnerCount t (n * t) s) + k, hi⟩
    let j : ℕ := (⊥ : YoungDiagram).runnerSortPerm t (n * t) ⟨r' * n + ℓ, hj⟩
    frobeniusSplit R t (hsymmZ R ((lam.rowLen i : ℤ) - (i : ℤ) + (j : ℤ))) =
      if r = r' then
        hsymmZ R (((lam.macdonaldQuot t r).rowLen k : ℤ) - (k : ℤ) + (ℓ : ℤ) +
          (lam.runnerCount t (n * t) r : ℤ) - (n : ℤ))
      else 0 := by
  intro i j
  obtain ⟨hi_lt, hri, hik⟩ := lam_block_orderEmb_eq ht hr hk hi
  obtain ⟨_, hj_lt, hsj, hjℓ⟩ := bot_block_orderEmb_eq ht n hr' hℓ hj
  have hbot_col : (⊥ : YoungDiagram).colLen 0 ≤ n * t := by simp
  have hℓ' : ℓ < (⊥ : YoungDiagram).runnerCount t (n * t) r' := by
    rwa [runnerCount_bot_mul ht n hr']
  rw [frobeniusSplit_hsymmZ ht]
  have hdvd_iff : ((t : ℤ) ∣ (lam.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)) ↔ r = r' := by
    rw [show (lam.rowLen i : ℤ) - (i : ℤ) + (j : ℤ) =
        ((lam.rowLen i : ℤ) - (i : ℤ) - 1) - (((⊥ : YoungDiagram).rowLen j : ℤ) - (j : ℤ) - 1)
          by rw [rowLen_bot]; ring,
      dvd_diff_mod_iff_of_eq_mod hri hsj]
    exact ⟨fun hd ↦ by by_contra hne; exact not_dvd_sub_of_lt hr hr' hne hd, by rintro rfl; simp⟩
  by_cases hrr' : r = r'
  · subst hrr'; rw [ite_eq_left (hdvd_iff.mpr rfl), ite_eq_left rfl]
    have hq := quotient_diff_index_eq ht hn hbot_col hr hr hi_lt hj_lt hri hsj (z := 0) (by simp)
      hk hik hℓ' hjℓ
    rw [rowLen_bot, macdonaldQuot_bot, rowLen_bot, runnerCount_bot_mul ht n hr] at hq
    rw [show ((lam.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)) / (t : ℤ) =
      ((lam.macdonaldQuot t r).rowLen k : ℤ) - (k : ℤ) + (ℓ : ℤ) +
        (lam.runnerCount t (n * t) r : ℤ) - (n : ℤ) by
      rw [show (lam.rowLen i : ℤ) - (i : ℤ) + (j : ℤ) =
        (lam.rowLen i : ℤ) - ((0 : ℕ) : ℤ) + (j : ℤ) - (i : ℤ) + 0 by ring, hq]; norm_num]
  · rw [ite_eq_right (mt hdvd_iff.mp hrr'), ite_eq_right hrr']

/-- Under $\varphi_t$, the `- j - 2 + z` Jacobi–Trudi generator
`hsymmZ R ((lam.rowLen i : ℤ) - i - j - 2 + z)` on block `(r, k)` and empty-diagram block
`(r', ℓ)` vanishes unless `(t : ℤ) ∣ r + r' + z`, in which case it reduces via Lemma 4.9. -/
theorem frobeniusSplit_hsymmZ_block_sum {t : ℕ} (ht : 1 ≤ t) {lam : YoungDiagram} {n : ℕ}
    (hn : lam.colLen 0 ≤ n * t) {r r' k ℓ : ℕ} (hr : r < t) (hr' : r' < t)
    (hk : k < lam.runnerCount t (n * t) r) (hℓ : ℓ < n)
    (hi : (∑ s ∈ Finset.range r, lam.runnerCount t (n * t) s) + k < n * t)
    (hj : r' * n + ℓ < n * t) (z : ℤ) :
    let i : ℕ := lam.runnerSortPerm t (n * t)
      ⟨(∑ s ∈ Finset.range r, lam.runnerCount t (n * t) s) + k, hi⟩
    let j : ℕ := (⊥ : YoungDiagram).runnerSortPerm t (n * t) ⟨r' * n + ℓ, hj⟩
    frobeniusSplit R t (hsymmZ R ((lam.rowLen i : ℤ) - (i : ℤ) - (j : ℤ) - 2 + z)) =
      if (t : ℤ) ∣ (r : ℤ) + (r' : ℤ) + z then
        hsymmZ R (((lam.macdonaldQuot t r).rowLen k : ℤ) - (k : ℤ) - (ℓ : ℤ) +
          (lam.runnerCount t (n * t) r : ℤ) - (n : ℤ) - 2 +
          ((r : ℤ) + (r' : ℤ) + z) / (t : ℤ))
      else 0 := by
  intro i j
  obtain ⟨hi_lt, hri, hik⟩ := lam_block_orderEmb_eq ht hr hk hi
  obtain ⟨_, hj_lt, hsj, hjℓ⟩ := bot_block_orderEmb_eq ht n hr' hℓ hj
  have hbot_col : (⊥ : YoungDiagram).colLen 0 ≤ n * t := by simp
  have hℓ' : ℓ < (⊥ : YoungDiagram).runnerCount t (n * t) r' := by
    rwa [runnerCount_bot_mul ht n hr']
  rw [frobeniusSplit_hsymmZ ht]
  have hdvd_iff : ((t : ℤ) ∣ (lam.rowLen i : ℤ) - (i : ℤ) - (j : ℤ) - 2 + z) ↔
      ((t : ℤ) ∣ (r : ℤ) + (r' : ℤ) + z) := by
    rw [show (lam.rowLen i : ℤ) - (i : ℤ) - (j : ℤ) - 2 + z =
        ((lam.rowLen i : ℤ) - (i : ℤ) - 1) +
          (((⊥ : YoungDiagram).rowLen j : ℤ) - (j : ℤ) - 1) + z by rw [rowLen_bot]; ring]
    exact dvd_mod_iff_of_eq_mod hri hsj
  by_cases hd : (t : ℤ) ∣ (r : ℤ) + (r' : ℤ) + z
  · rw [ite_eq_left (hdvd_iff.mpr hd), ite_eq_left hd]
    have hq := quotient_sum_index_eq ht hn hbot_col hr hr' hi_lt hj_lt hri hsj hd hk hik hℓ' hjℓ
    rw [rowLen_bot, macdonaldQuot_bot, rowLen_bot, runnerCount_bot_mul ht n hr'] at hq
    rw [show ((lam.rowLen i : ℤ) - (i : ℤ) - (j : ℤ) - 2 + z) / (t : ℤ) =
      ((lam.macdonaldQuot t r).rowLen k : ℤ) - (k : ℤ) - (ℓ : ℤ) +
        (lam.runnerCount t (n * t) r : ℤ) - (n : ℤ) - 2 +
        ((r : ℤ) + (r' : ℤ) + z) / (t : ℤ) by
      rw [show (lam.rowLen i : ℤ) - (i : ℤ) - (j : ℤ) - 2 + z =
        (lam.rowLen i : ℤ) + ((0 : ℕ) : ℤ) - ((i : ℤ) + 1) - ((j : ℤ) + 1) + z by ring, hq]
      norm_num; ring]
  · rw [ite_eq_right (mt hdvd_iff.mp hd), ite_eq_right hd]

/-- Specialization of `frobeniusSplit_hsymmZ_block_sum` to `z = 0` (`- i - j - 2`, for `o`/`sp`). -/
theorem frobeniusSplit_hsymmZ_block_sum_zero {t : ℕ} (ht : 1 ≤ t) {lam : YoungDiagram} {n : ℕ}
    (hn : lam.colLen 0 ≤ n * t) {r r' k ℓ : ℕ} (hr : r < t) (hr' : r' < t)
    (hk : k < lam.runnerCount t (n * t) r) (hℓ : ℓ < n)
    (hi : (∑ s ∈ Finset.range r, lam.runnerCount t (n * t) s) + k < n * t)
    (hj : r' * n + ℓ < n * t) :
    let i : ℕ := lam.runnerSortPerm t (n * t)
      ⟨(∑ s ∈ Finset.range r, lam.runnerCount t (n * t) s) + k, hi⟩
    let j : ℕ := (⊥ : YoungDiagram).runnerSortPerm t (n * t) ⟨r' * n + ℓ, hj⟩
    frobeniusSplit R t (hsymmZ R ((lam.rowLen i : ℤ) - (i : ℤ) - (j : ℤ) - 2)) =
      if r = 0 ∧ r' = 0 then
        hsymmZ R (((lam.macdonaldQuot t 0).rowLen k : ℤ) - (k : ℤ) - (ℓ : ℤ) +
          (lam.runnerCount t (n * t) 0 : ℤ) - (n : ℤ) - 2)
      else if r ≠ 0 ∧ r' = t - r then
        hsymmZ R (((lam.macdonaldQuot t r).rowLen k : ℤ) - (k : ℤ) - (ℓ : ℤ) +
          (lam.runnerCount t (n * t) r : ℤ) - (n : ℤ) - 1)
      else 0 := by
  intro i j
  have h := frobeniusSplit_hsymmZ_block_sum (R := R) ht hn hr hr' hk hℓ hi hj 0
  dsimp only at h
  rw [show (lam.rowLen i : ℤ) - (i : ℤ) - (j : ℤ) - 2 + 0 =
      (lam.rowLen i : ℤ) - (i : ℤ) - (j : ℤ) - 2 by ring, add_zero] at h
  rw [h]
  have hdvd_iff : ((t : ℤ) ∣ (r : ℤ) + (r' : ℤ)) ↔ (r = 0 ∧ r' = 0) ∨ (r ≠ 0 ∧ r' = t - r) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq⟩
      have : q = 0 ∨ q = 1 := by
        rcases lt_or_ge q 0 with h0 | h0
        · have : (t : ℤ) * q ≤ -(t : ℤ) := by nlinarith
          omega
        · rcases lt_or_ge q 2 with h2 | h2
          · omega
          · have : 2 * (t : ℤ) ≤ (t : ℤ) * q := by nlinarith
            omega
      rcases this with rfl | rfl <;> [left; right] <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨hr0, rfl⟩) <;> [exact ⟨0, by simp⟩; exact ⟨1, by omega⟩]
  by_cases h0 : r = 0 ∧ r' = 0
  · obtain ⟨rfl, rfl⟩ := h0
    rw [ite_eq_left (hdvd_iff.mpr (Or.inl ⟨rfl, rfl⟩)), ite_eq_left ⟨rfl, rfl⟩]; norm_num
  · by_cases htr : r ≠ 0 ∧ r' = t - r
    · rw [ite_eq_left (hdvd_iff.mpr (Or.inr htr)), ite_eq_right h0, ite_eq_left htr,
        show ((r : ℤ) + (r' : ℤ)) / (t : ℤ) = 1 by
          rw [show (r : ℤ) + (r' : ℤ) = (t : ℤ) by omega, Int.ediv_self (by omega)]]
      congr 1; ring
    · rw [ite_eq_right (mt hdvd_iff.mp (by tauto)), ite_eq_right h0, ite_eq_right htr]

/-- Specialization of `frobeniusSplit_hsymmZ_block_sum` to `z = 1` (`- i - j - 1`, for `so`). -/
theorem frobeniusSplit_hsymmZ_block_sum_one {t : ℕ} (ht : 1 ≤ t) {lam : YoungDiagram} {n : ℕ}
    (hn : lam.colLen 0 ≤ n * t) {r r' k ℓ : ℕ} (hr : r < t) (hr' : r' < t)
    (hk : k < lam.runnerCount t (n * t) r) (hℓ : ℓ < n)
    (hi : (∑ s ∈ Finset.range r, lam.runnerCount t (n * t) s) + k < n * t)
    (hj : r' * n + ℓ < n * t) :
    let i : ℕ := lam.runnerSortPerm t (n * t)
      ⟨(∑ s ∈ Finset.range r, lam.runnerCount t (n * t) s) + k, hi⟩
    let j : ℕ := (⊥ : YoungDiagram).runnerSortPerm t (n * t) ⟨r' * n + ℓ, hj⟩
    frobeniusSplit R t (hsymmZ R ((lam.rowLen i : ℤ) - (i : ℤ) - (j : ℤ) - 1)) =
      if r + r' + 1 = t then
        hsymmZ R (((lam.macdonaldQuot t r).rowLen k : ℤ) - (k : ℤ) - (ℓ : ℤ) +
          (lam.runnerCount t (n * t) r : ℤ) - (n : ℤ) - 1)
      else 0 := by
  intro i j
  have h := frobeniusSplit_hsymmZ_block_sum (R := R) ht hn hr hr' hk hℓ hi hj 1
  dsimp only at h
  rw [show (lam.rowLen i : ℤ) - (i : ℤ) - (j : ℤ) - 2 + 1 =
      (lam.rowLen i : ℤ) - (i : ℤ) - (j : ℤ) - 1 by ring] at h
  rw [h]
  have hdvd_iff : ((t : ℤ) ∣ (r : ℤ) + (r' : ℤ) + 1) ↔ r + r' + 1 = t := by
    refine ⟨?_, fun _ ↦ ⟨1, by omega⟩⟩
    rintro ⟨q, hq⟩
    have hq1 : q = 1 := by
      rcases lt_trichotomy q 1 with hq0 | rfl | hq2
      · have : (t : ℤ) * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
      · rfl
      · have : 2 * (t : ℤ) ≤ (t : ℤ) * q := by nlinarith
        omega
    subst hq1; omega
  by_cases hsum : r + r' + 1 = t
  · rw [ite_eq_left (hdvd_iff.mpr hsum), ite_eq_left hsum,
      show ((r : ℤ) + (r' : ℤ) + 1) / (t : ℤ) = 1 by
        rw [show (r : ℤ) + (r' : ℤ) + 1 = (t : ℤ) by omega, Int.ediv_self (by omega)]]
    congr 1; ring
  · rw [ite_eq_right (mt hdvd_iff.mp hsum), ite_eq_right hsum]

/-- Closed block-entry formula for `frobeniusSplit R t` applied to `univOrthogonalMatrix`. -/
theorem frobeniusSplit_univOrthogonal_block_entry {t : ℕ} (ht : 1 ≤ t) {lam : YoungDiagram}
    {n : ℕ} (hn : lam.colLen 0 ≤ n * t) {r r' k ℓ : ℕ} (hr : r < t) (hr' : r' < t)
    (hk : k < lam.runnerCount t (n * t) r) (hℓ : ℓ < n)
    (hi : (∑ s ∈ Finset.range r, lam.runnerCount t (n * t) s) + k < n * t)
    (hj : r' * n + ℓ < n * t) :
    let i : Fin (n * t) := lam.runnerSortPerm t (n * t)
      ⟨(∑ s ∈ Finset.range r, lam.runnerCount t (n * t) s) + k, hi⟩
    let j : Fin (n * t) := (⊥ : YoungDiagram).runnerSortPerm t (n * t) ⟨r' * n + ℓ, hj⟩
    frobeniusSplit R t (univOrthogonalMatrix R lam (n * t) i j) =
      if r = 0 ∧ r' = 0 then
        hsymmZ R (((lam.macdonaldQuot t 0).rowLen k : ℤ) - (k : ℤ) + (ℓ : ℤ) +
          (lam.runnerCount t (n * t) 0 : ℤ) - (n : ℤ)) -
          hsymmZ R (((lam.macdonaldQuot t 0).rowLen k : ℤ) - (k : ℤ) - (ℓ : ℤ) +
            (lam.runnerCount t (n * t) 0 : ℤ) - (n : ℤ) - 2)
      else if r ≠ 0 ∧ r' = r ∧ r' = t - r then
        hsymmZ R (((lam.macdonaldQuot t r).rowLen k : ℤ) - (k : ℤ) + (ℓ : ℤ) +
          (lam.runnerCount t (n * t) r : ℤ) - (n : ℤ)) -
          hsymmZ R (((lam.macdonaldQuot t r).rowLen k : ℤ) - (k : ℤ) - (ℓ : ℤ) +
            (lam.runnerCount t (n * t) r : ℤ) - (n : ℤ) - 1)
      else if r ≠ 0 ∧ r' = r then
        hsymmZ R (((lam.macdonaldQuot t r).rowLen k : ℤ) - (k : ℤ) + (ℓ : ℤ) +
          (lam.runnerCount t (n * t) r : ℤ) - (n : ℤ))
      else if r ≠ 0 ∧ r' = t - r then
        -hsymmZ R (((lam.macdonaldQuot t r).rowLen k : ℤ) - (k : ℤ) - (ℓ : ℤ) +
          (lam.runnerCount t (n * t) r : ℤ) - (n : ℤ) - 1)
      else 0 := by
  intro i j
  rw [univOrthogonalMatrix_apply, map_sub,
    frobeniusSplit_hsymmZ_block_diff ht hn hr hr' hk hℓ hi hj,
    frobeniusSplit_hsymmZ_block_sum_zero ht hn hr hr' hk hℓ hi hj]
  rcases eq_or_ne r 0 with rfl | hr0
  · by_cases hr'0 : r' = 0
    · subst hr'0; simp
    · simp only [true_and, hr'0, Ne.symm hr'0, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
        sub_zero]
  · by_cases hrr' : r' = r
    · subst hrr'
      by_cases hmid : r' = t - r'
      · rw [ite_eq_left rfl, ite_eq_right (fun h ↦ hr0 h.1),
          ite_eq_left ⟨hr0, hmid⟩, ite_eq_right (fun h ↦ hr0 h.1),
          ite_eq_left ⟨hr0, rfl, hmid⟩]
      · rw [ite_eq_left rfl, ite_eq_right (fun h ↦ hr0 h.1), ite_eq_right (fun h ↦ hmid h.2),
          ite_eq_right (fun h ↦ hr0 h.1), ite_eq_right (fun h ↦ hmid h.2.2),
          ite_eq_left ⟨hr0, rfl⟩, sub_zero]
    · by_cases htr : r' = t - r
      · subst htr
        rw [ite_eq_right (Ne.symm hrr'), ite_eq_right (fun h ↦ hr0 h.1),
          ite_eq_left ⟨hr0, rfl⟩, ite_eq_right (fun h ↦ hr0 h.1),
          ite_eq_right (fun h ↦ hrr' h.2.1), ite_eq_right (fun h ↦ hrr' h.2),
          ite_eq_left ⟨hr0, rfl⟩, zero_sub]
      · rw [ite_eq_right (Ne.symm hrr'), ite_eq_right (fun h ↦ hr0 h.1),
          ite_eq_right (fun h ↦ htr h.2), ite_eq_right (fun h ↦ hr0 h.1),
          ite_eq_right (fun h ↦ hrr' h.2.1), ite_eq_right (fun h ↦ hrr' h.2),
          ite_eq_right (fun h ↦ htr h.2), sub_zero]

/-- Closed block-entry formula for `frobeniusSplit R t` applied to `univOddOrthogonalMatrix`. -/
theorem frobeniusSplit_univOddOrthogonal_block_entry {t : ℕ} (ht : 1 ≤ t) {lam : YoungDiagram}
    {n : ℕ} (hn : lam.colLen 0 ≤ n * t) {r r' k ℓ : ℕ} (hr : r < t) (hr' : r' < t)
    (hk : k < lam.runnerCount t (n * t) r) (hℓ : ℓ < n)
    (hi : (∑ s ∈ Finset.range r, lam.runnerCount t (n * t) s) + k < n * t)
    (hj : r' * n + ℓ < n * t) :
    let i : Fin (n * t) := lam.runnerSortPerm t (n * t)
      ⟨(∑ s ∈ Finset.range r, lam.runnerCount t (n * t) s) + k, hi⟩
    let j : Fin (n * t) := (⊥ : YoungDiagram).runnerSortPerm t (n * t) ⟨r' * n + ℓ, hj⟩
    frobeniusSplit R t (univOddOrthogonalMatrix R lam (n * t) i j) =
      if r' = r ∧ r + r' + 1 = t then
        hsymmZ R (((lam.macdonaldQuot t r).rowLen k : ℤ) - (k : ℤ) + (ℓ : ℤ) +
          (lam.runnerCount t (n * t) r : ℤ) - (n : ℤ)) +
          hsymmZ R (((lam.macdonaldQuot t r).rowLen k : ℤ) - (k : ℤ) - (ℓ : ℤ) +
            (lam.runnerCount t (n * t) r : ℤ) - (n : ℤ) - 1)
      else if r' = r then
        hsymmZ R (((lam.macdonaldQuot t r).rowLen k : ℤ) - (k : ℤ) + (ℓ : ℤ) +
          (lam.runnerCount t (n * t) r : ℤ) - (n : ℤ))
      else if r + r' + 1 = t then
        hsymmZ R (((lam.macdonaldQuot t r).rowLen k : ℤ) - (k : ℤ) - (ℓ : ℤ) +
          (lam.runnerCount t (n * t) r : ℤ) - (n : ℤ) - 1)
      else 0 := by
  intro i j
  rw [univOddOrthogonalMatrix_apply, map_add,
    frobeniusSplit_hsymmZ_block_diff ht hn hr hr' hk hℓ hi hj,
    frobeniusSplit_hsymmZ_block_sum_one ht hn hr hr' hk hℓ hi hj]
  by_cases hrr' : r' = r <;> by_cases hsum : r + r' + 1 = t
  · rw [ite_eq_left hrr'.symm, ite_eq_left hsum, ite_eq_left ⟨hrr', hsum⟩]
  · rw [ite_eq_left hrr'.symm, ite_eq_right hsum, ite_eq_right (fun h ↦ hsum h.2),
      ite_eq_left hrr', add_zero]
  · rw [ite_eq_right (Ne.symm hrr'), ite_eq_left hsum, ite_eq_right (fun h ↦ hrr' h.1),
      ite_eq_right hrr', zero_add]
  · rw [ite_eq_right (Ne.symm hrr'), ite_eq_right hsum, ite_eq_right (fun h ↦ hrr' h.1),
      ite_eq_right hrr', add_zero]

end RunnerQuotientEntries

/-! ### 2. Concrete Core and Non-Vanishing Polynomial Helpers -/

section WitnessHelpers

theorem rowLen_ofRowLensFin_nat {m : ℕ} (f : Fin m → ℕ) (hf : Antitone f) (i : ℕ) :
    (ofRowLensFin f hf).rowLen i = if hi : i < m then f ⟨i, hi⟩ else 0 := by
  split_ifs with hi
  · exact rowLen_ofRowLensFin f hf ⟨i, hi⟩
  · exact rowLen_ofRowLensFin_eq_zero_of_le f hf (Nat.le_of_not_lt hi)

theorem tCore_eq_of_runnerCount_eq {t : ℕ} (ht : 1 ≤ t) {lam mu : YoungDiagram} {n : ℕ}
    (hlam : lam.colLen 0 ≤ n * t) (hmu : mu.colLen 0 ≤ n * t)
    (hrc : ∀ r < t, lam.runnerCount t (n * t) r = mu.runnerCount t (n * t) r) :
    lam.macdonaldCore t = mu.macdonaldCore t := by
  have hcharge : lam.pAbacusCharge t ht = mu.pAbacusCharge t ht := funext fun s ↦ by
    let r : Fin t := (YoungDiagram.macdonaldIdxEquiv t).symm s
    have h1 := YoungDiagram.runnerCount_eq_toNat_macdonaldChargeShift ht lam n hlam r
    have h2 := YoungDiagram.runnerCount_eq_toNat_macdonaldChargeShift ht mu n hmu r
    have hto : (YoungDiagram.macdonaldChargeShift ht lam n r + 1).toNat =
        (YoungDiagram.macdonaldChargeShift ht mu n r + 1).toNat := by
      rw [← h1.1, ← h2.1, hrc r.1 r.2]
    have heq_mc : YoungDiagram.macdonaldChargeShift ht lam n r =
        YoungDiagram.macdonaldChargeShift ht mu n r := by
      have := h1.2.2; have := h2.2.2; omega
    rw [YoungDiagram.macdonaldChargeShift_def, YoungDiagram.macdonaldChargeShift_def,
      Equiv.apply_symm_apply] at heq_mc
    linarith
  have hrun : (fun r : Fin t ↦ (lam.macdonaldCore t).abacusRunner t r.1) =
      (fun r : Fin t ↦ (mu.macdonaldCore t).abacusRunner t r.1) := funext fun r ↦ by
    rw [YoungDiagram.abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht
        (YoungDiagram.isCore_macdonaldCore ht lam) r,
      YoungDiagram.abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht
        (YoungDiagram.isCore_macdonaldCore ht mu) r,
      YoungDiagram.pAbacusCharge_macdonaldCore ht lam,
      YoungDiagram.pAbacusCharge_macdonaldCore ht mu, hcharge]
  exact (YoungDiagram.shiftedBetaSet_inj.mp
    (by rw [← Abacus.interleaveRunners_abacusRunner ht (lam.macdonaldCore t),
      ← Abacus.interleaveRunners_abacusRunner ht (mu.macdonaldCore t), hrun])).2

/-- Row-dominance predicate on `MvPolynomial (Fin N) R` with coefficient `1` at `w`. -/
def IsRowDom {R : Type*} [CommRing R] (N : ℕ) (P : MvPolynomial (Fin N) R)
    (w : Fin N →₀ ℕ) : Prop :=
  P.coeff w = 1 ∧
    ∀ u : Fin N →₀ ℕ, P.coeff u ≠ 0 → ∀ k : ℕ,
      ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val u i ≤
        ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val w i

theorem isRowDom_diagramSchurPoly {R : Type*} [CommRing R] {N : ℕ} {ξ : YoungDiagram}
    (hξ : ξ.colLen 0 ≤ N) :
    IsRowDom N (diagramSchurPoly N R ξ) (rowLenWeight N ξ) := by
  refine ⟨coeff_diagramSchurPoly_rowLenWeight hξ, fun u hu k ↦ ?_⟩
  have hnot : ¬ (ξ.rowLens.take k).sum <
      ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val u i :=
    fun hlt ↦ hu (coeff_diagramSchurPoly_eq_zero_of_sum_lt hlt)
  have htake : (ξ.rowLens.take k).sum = ∑ i ∈ Finset.range k, ξ.rowLen i := by
    rw [YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
      YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
  have hmap : ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val (rowLenWeight N ξ) i =
      ∑ i ∈ Finset.range k, ξ.rowLen i :=
    Finset.sum_congr rfl fun i _ ↦ congrFun (mapDomain_rowLenWeight hξ) i
  omega

theorem isRowDom_mul {R : Type*} [CommRing R] {N : ℕ}
    {P₁ P₂ : MvPolynomial (Fin N) R} {w₁ w₂ : Fin N →₀ ℕ}
    (h₁ : IsRowDom N P₁ w₁) (h₂ : IsRowDom N P₂ w₂) :
    IsRowDom N (P₁ * P₂) (w₁ + w₂) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (w₁, w₂)]
    · rw [h₁.1, h₂.1, mul_one]
    · rintro ⟨p, q⟩ hpq hne
      rw [Finset.mem_antidiagonal] at hpq
      by_contra hmul_ne
      have hp_eq (k : ℕ) :
          ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val p i =
            ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val w₁ i := by
        have hle1 := h₁.2 p (left_ne_zero_of_mul hmul_ne) k
        have hle2 := h₂.2 q (right_ne_zero_of_mul hmul_ne) k
        have htot : (∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val p i) +
            (∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val q i) =
            (∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val w₁ i) +
              (∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val w₂ i) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simpa only [Finsupp.mapDomain_add, Finsupp.add_apply] using
            DFunLike.congr_fun (congrArg (Finsupp.mapDomain Fin.val) hpq) i
        omega
      have hp_w₁ : p = w₁ := by
        ext j
        have hs1 := hp_eq ((j : ℕ) + 1); have hs0 := hp_eq (j : ℕ)
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          Finsupp.mapDomain_apply_of_injective Fin.val_injective,
          Finsupp.mapDomain_apply_of_injective Fin.val_injective] at hs1
        omega
      exact hne (Prod.ext hp_w₁ (add_left_cancel (hp_w₁ ▸ hpq)))
    · intro hnot; rw [Finset.mem_antidiagonal] at hnot; exact (hnot rfl).elim
  · intro u hu k
    rw [MvPolynomial.coeff_mul] at hu
    obtain ⟨⟨p, q⟩, hpq, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    rw [Finset.mem_antidiagonal] at hpq
    have hp := h₁.2 p (left_ne_zero_of_mul hmul) k
    have hq := h₂.2 q (right_ne_zero_of_mul hmul) k
    have hmap_u : ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val u i =
        (∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val p i) +
          (∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val q i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← hpq, Finsupp.mapDomain_add, Finsupp.add_apply]
    have hmap_w : ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val (w₁ + w₂) i =
        (∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val w₁ i) +
          (∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val w₂ i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finsupp.mapDomain_add, Finsupp.add_apply]
    omega

/-- Top-degree specialization invariant for symmetric functions of degree `≤ deg`. -/
def IsTopPoly {R : Type*} [CommRing R] (N deg : ℕ)
    (P : MvPolynomial (Fin N) R) (x : SymmetricFunction R) : Prop :=
  (∀ d, deg < d → x d = 0) ∧
    (stableSymmetricProj R deg N (x deg) : MvPolynomial (Fin N) R) = P ∧
    P.IsHomogeneous deg

theorem top_deg_eq_sum_of {R : Type*} [CommRing R] {x : SymmetricFunction R} {a : ℕ}
    (hgt : ∀ d : ℕ, a < d → x d = 0) :
    x = ∑ p ∈ Finset.range (a + 1),
      DirectSum.of (fun p ↦ ↥(stableSymmetricSubmodule R p)) p (x p) := by
  ext d : 1; rw [DirectSum.sum_apply]
  by_cases hd : d ≤ a
  · rw [Finset.sum_eq_single d (fun p _ hpd ↦ by rw [DirectSum.of_eq_of_ne _ _ _ hpd.symm])
        fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)) hnot,
      DirectSum.of_eq_same]
  · rw [hgt d (Nat.lt_of_not_ge hd)]
    exact (Finset.sum_eq_zero fun p hp ↦ by
      rw [DirectSum.of_eq_of_ne _ _ _ (by have := Finset.mem_range.mp hp; omega)]).symm

theorem isTopPoly_mul {R : Type*} [CommRing R] {N d₁ d₂ : ℕ}
    {P₁ P₂ : MvPolynomial (Fin N) R} {x₁ x₂ : SymmetricFunction R}
    (h₁ : IsTopPoly N d₁ P₁ x₁) (h₂ : IsTopPoly N d₂ P₂ x₂) :
    IsTopPoly N (d₁ + d₂) (P₁ * P₂) (x₁ * x₂) := by
  have hexp (d : ℕ) : (x₁ * x₂) d =
      ∑ p ∈ Finset.range (d₁ + 1), ∑ q ∈ Finset.range (d₂ + 1),
        (DirectSum.of (fun i ↦ ↥(stableSymmetricSubmodule R i)) p (x₁ p) *
          DirectSum.of (fun i ↦ ↥(stableSymmetricSubmodule R i)) q (x₂ q) :
          SymmetricFunction R) d := by
    conv_lhs => rw [top_deg_eq_sum_of h₁.1, top_deg_eq_sum_of h₂.1]
    simp_rw [Finset.sum_mul, Finset.mul_sum, DirectSum.sum_apply]
  refine ⟨fun d hd ↦ ?_, ?_, h₁.2.2.mul h₂.2.2⟩
  · rw [hexp d]
    refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ ?_
    have hp' : p ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hq' : q ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [DirectSum.of_mul_of, DirectSum.of_eq_of_ne _ _ _ (by omega)]
  · have htop : (x₁ * x₂) (d₁ + d₂) =
        (DirectSum.of (fun i ↦ ↥(stableSymmetricSubmodule R i)) d₁ (x₁ d₁) *
          DirectSum.of (fun i ↦ ↥(stableSymmetricSubmodule R i)) d₂ (x₂ d₂) :
          SymmetricFunction R) (d₁ + d₂) := by
      rw [hexp (d₁ + d₂), Finset.sum_eq_single d₁ _ fun h ↦ absurd (Finset.mem_range.mpr
            (Nat.lt_succ_self _)) h]
      · exact Finset.sum_eq_single d₂ (fun q _ hq ↦ by
            rw [DirectSum.of_mul_of, DirectSum.of_eq_of_ne _ _ _ (by omega)])
          fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
      · intro p hp hp1
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hp' : p ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        have hq' : q ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        rw [DirectSum.of_mul_of, DirectSum.of_eq_of_ne _ _ _ (by omega)]
    rw [htop, ← homogeneousComponent_specialization, map_mul, specialization_of, specialization_of,
      h₁.2.1, h₂.2.1, MvPolynomial.homogeneousComponent_of_mem (h₁.2.2.mul h₂.2.2), ite_eq_left rfl]

theorem isTopPoly_univOrthogonal (R : Type*) [CommRing R] (N : ℕ) (q : YoungDiagram) :
    IsTopPoly N q.card (diagramSchurPoly N R q) (univOrthogonal R q) := by
  refine ⟨fun _ hd ↦ univOrthogonal_apply_eq_zero_of_gt q hd, ?_,
    isHomogeneous_diagramSchurPoly⟩
  rw [univOrthogonal_apply_card, coe_stableSymmetricProj_stableSchur,
    schurPoly_fin_shapePartition]

theorem isTopPoly_univSymplectic (R : Type*) [CommRing R] (N : ℕ) (q : YoungDiagram) :
    IsTopPoly N q.card (diagramSchurPoly N R q) (univSymplectic R q) := by
  refine ⟨fun _ hd ↦ univSymplectic_apply_eq_zero_of_gt q hd, ?_,
    isHomogeneous_diagramSchurPoly⟩
  rw [univSymplectic_apply_card, coe_stableSymmetricProj_stableSchur,
    schurPoly_fin_shapePartition]

theorem isTopPoly_univOddOrthogonal (R : Type*) [CommRing R] (N : ℕ) (q : YoungDiagram) :
    IsTopPoly N q.card (diagramSchurPoly N R q) (univOddOrthogonal R q) := by
  refine ⟨fun _ hd ↦ univOddOrthogonal_apply_eq_zero_of_gt q hd, ?_,
    isHomogeneous_diagramSchurPoly⟩
  rw [univOddOrthogonal_apply_card, coe_stableSymmetricProj_stableSchur,
    schurPoly_fin_shapePartition]

theorem isTopPoly_univOddOrthogonalMinus (R : Type*) [CommRing R] (N : ℕ) (q : YoungDiagram) :
    IsTopPoly N q.card (diagramSchurPoly N R q) (univOddOrthogonalMinus R q) := by
  refine ⟨fun _ hd ↦ univOddOrthogonalMinus_apply_eq_zero_of_gt q hd, ?_,
    isHomogeneous_diagramSchurPoly⟩
  rw [univOddOrthogonalMinus_apply_card, coe_stableSymmetricProj_stableSchur,
    schurPoly_fin_shapePartition]

theorem isTopPoly_univRational (R : Type*) [CommRing R] (N : ℕ) (q₁ q₂ : YoungDiagram) :
    IsTopPoly N (q₁.card + q₂.card)
      (diagramSchurPoly N R q₁ * diagramSchurPoly N R q₂) (univRational R q₁ q₂) := by
  refine ⟨fun _ hd ↦ univRational_apply_eq_zero_of_gt q₁ q₂ hd, ?_,
    isHomogeneous_diagramSchurPoly.mul isHomogeneous_diagramSchurPoly⟩
  rw [univRational_apply_card_add_card, ← homogeneousComponent_specialization, map_mul,
    specialization_of, specialization_of, coe_stableSymmetricProj_stableSchur,
    coe_stableSymmetricProj_stableSchur, schurPoly_fin_shapePartition,
    schurPoly_fin_shapePartition, MvPolynomial.homogeneousComponent_of_mem
      (isHomogeneous_diagramSchurPoly.mul isHomogeneous_diagramSchurPoly),
    ite_eq_left rfl]

theorem isTopPoly_one (R : Type*) [CommRing R] (N : ℕ) :
    IsTopPoly N 0 (1 : MvPolynomial (Fin N) R) (1 : SymmetricFunction R) := by
  refine ⟨fun d hd ↦ ?_, ?_, MvPolynomial.isHomogeneous_one (Fin N) R⟩
  · rw [← of_stableSymmetricOne, DirectSum.of_eq_of_ne _ _ _ hd.ne']
  · rw [← homogeneousComponent_specialization, map_one,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_one (Fin N) R),
      ite_eq_left rfl]

theorem isRowDom_one (R : Type*) [CommRing R] (N : ℕ) :
    IsRowDom N (1 : MvPolynomial (Fin N) R) 0 := by
  refine ⟨by simp, fun u hu k ↦ ?_⟩
  have hu0 : u = 0 := by
    by_contra hne
    rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm hne)] at hu
    exact hu rfl
  subst hu0; simp

theorem ne_zero_of_isTopPoly_of_isRowDom {R : Type*} [CommRing R] [Nontrivial R]
    {N deg : ℕ} {P : MvPolynomial (Fin N) R} {x : SymmetricFunction R} {w : Fin N →₀ ℕ}
    (htop : IsTopPoly N deg P x) (hdom : IsRowDom N P w) : x ≠ 0 := by
  intro h0
  have hdeg := congrArg (fun z : SymmetricFunction R ↦
    (stableSymmetricProj R deg N (z deg) : MvPolynomial (Fin N) R)) h0
  rw [DirectSum.zero_apply, map_zero, Submodule.coe_zero, htop.2.1] at hdeg
  have hc := congrArg (MvPolynomial.lcoeff R w) hdeg
  rw [MvPolynomial.lcoeff_apply, hdom.1, map_zero] at hc
  exact one_ne_zero hc

end WitnessHelpers

end Papers.arxiv_2212_07343
