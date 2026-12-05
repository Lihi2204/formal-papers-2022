module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bartoli, Giovanni Zini, Ferdinando
   Zullo, "Non-minimum tensor rank Gabidulin codes", arXiv:2201.08242,
   https://arxiv.org/abs/2201.08242, DOI: https://doi.org/10.1016/j.laa.2022.06.012. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_08242.FrobeniusMatrix

/-!
# Rank Classification of the $10 \times 10$ Frobenius-Orbit Matrix

This module formalizes Appendix Theorem `Th:Ranghi` of `arXiv:2201.08242`:
for each of the three solution families `(R1)`, `(R2)`, `(R3)` of System `(3)` over a degree-four
finite-field extension $\mathbb{F}_{q^4} / \mathbb{F}_q$ and eight distinct nonzero parameters
$\lambda_0, \ldots, \lambda_7 \in \mathbb{F}_q^\times$, the $10 \times 10$ Frobenius-orbit matrix
`frobSystemMatrix F Y Z lam` has exact rank `2` in case `(R1)` and `6` in cases `(R2)` and
`(R3)`, hence strictly less than `10` in all branches, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_08242.thm_ranghi_R1`,
  `Papers.arxiv_2201_08242.thm_ranghi_R1_of_not_both`: first branch `(R1)` giving
  `rank = 2` whenever `Y ∈ F` or `Z ∈ F` (with non-vanishing denominators `stepOneN` or with
  `¬ (Y ∈ F ∧ Z ∈ F)`).
* `Papers.arxiv_2201_08242.thm_ranghi_R2`: second branch `(R2)` giving `rank = 6` when
  `Y ∉ frobeniusPow F E 2` and `Z = ρ Y^{q+1}` (`ρ : Fˣ`).
* `Papers.arxiv_2201_08242.thm_ranghi_R3`: third branch `(R3)` giving `rank = 6` when
  `Z ∉ frobeniusPow F E 2` and `Y = ρ / Z^{q^2+q}` (`ρ : Fˣ`).
* `Papers.arxiv_2201_08242.thm_ranghi_rank_lt_ten`: combined rank upper bound
  `(frobSystemMatrix F Y Z lam).rank < 10` across all three solution branches.

## Source correspondence

* `arXiv:2201.08242` (`main.tex`):
  * Appendix  (`main.tex:650–686`): `thm_ranghi_R1`,
    `thm_ranghi_R1_of_not_both`, `thm_ranghi_R2`, `thm_ranghi_R3`, `thm_ranghi_rank_lt_ten`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_08242

open scoped Matrix

private lemma frob_apply {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] (x : E) :
    FiniteField.frobeniusAlgHom F E x = x ^ Fintype.card F := by
  have h := TauCeti.FiniteField.frobeniusAlgHom_pow_apply (K := F) (A := E) 1 x
  rwa [pow_one, pow_one, Nat.card_eq_fintype_card] at h

private lemma add_pow_card (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (a b : E) :
    (a + b) ^ Fintype.card F = a ^ Fintype.card F + b ^ Fintype.card F := by
  rw [← frob_apply (F := F), map_add, frob_apply, frob_apply]

private lemma sub_pow_card (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (a b : E) :
    (a - b) ^ Fintype.card F = a ^ Fintype.card F - b ^ Fintype.card F := by
  rw [← frob_apply (F := F), map_sub, frob_apply, frob_apply]

private lemma neg_pow_card (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (a : E) :
    (-a) ^ Fintype.card F = -a ^ Fintype.card F := by
  rw [← frob_apply (F := F), map_neg, frob_apply]

private lemma algebraMap_pow_card {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (c : F) :
    (algebraMap F E c) ^ Fintype.card F = algebraMap F E c := by
  rw [← map_pow, FiniteField.pow_card]

private lemma mem_frobeniusPow_one_iff {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {x : E} :
    x ∈ IntermediateField.frobeniusPow F E 1 ↔ x ^ Fintype.card F = x := by
  rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card, pow_one]

private lemma pow_card_pow_four {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) (x : E) :
    x ^ (Fintype.card F ^ 4) = x := by
  have _ : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  have _ : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = Fintype.card F ^ 4 := by
    simpa [Nat.card_eq_fintype_card, hdim] using Module.natCard_eq_pow_finrank (K := F) (V := E)
  rw [← hcard]
  exact FiniteField.pow_card x

/-! ### Exact Rank Classification of `frobSystemMatrix` -/

section ThmRanghi

/-- First branch of the rank classification: over a degree-four finite-field extension `E / F`,
if `Y` or `Z` lies in `frobeniusPow F E 1` and `stepOneN F Y Z (lam j) ≠ 0` for all `j : Fin 8`,
then `(frobSystemMatrix F Y Z lam).rank = 2`. -/
theorem thm_ranghi_R1 {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) {Y Z : E} {lam : Fin 8 → F}
    (hR1 : Y ∈ IntermediateField.frobeniusPow F E 1 ∨
      Z ∈ IntermediateField.frobeniusPow F E 1)
    (hN : ∀ j : Fin 8, stepOneN F Y Z (lam j) ≠ 0) :
    (frobSystemMatrix F Y Z lam).rank = 2 := by
  set M := frobSystemMatrix F Y Z lam
  set q := Fintype.card F with hq_def
  have hadd_q (a b : E) : (a + b) ^ q = a ^ q + b ^ q := add_pow_card F a b
  have halg_q (c : F) : (algebraMap F E c) ^ q = algebraMap F E c := algebraMap_pow_card c
  have hcol_rel : ∀ j : Fin 8, ∀ i : Fin 10,
      M i (Fin.castLE (by decide) j) = algebraMap F E (lam j) * M i 8 + M i 9 := by
    intro j
    let L := algebraMap F E (lam j)
    set D := stepOneD F Y Z (lam j) with hD_def
    set N := stepOneN F Y Z (lam j) with hN_def
    have hD_unfold : D = L * Z ^ (q ^ 2) * Y + 1 := by rw [hD_def, stepOneD_apply, ← hq_def]
    have hN_unfold : N = L * Z ^ (q ^ 2) * Y ^ q + 1 := by rw [hN_def, stepOneN_apply, ← hq_def]
    have hNj : N ≠ 0 := hN j
    have h26 : M 2 (Fin.castLE (by decide) j) = L * M 2 8 + M 2 9 ∧
        M 6 (Fin.castLE (by decide) j) = L * M 6 8 + M 6 9 := by
      rcases hR1 with hY1 | hZ1
      · rw [mem_frobeniusPow_one_iff, ← hq_def] at hY1
        have hDN : D = N := by rw [hD_unfold, hN_unfold, hY1]
        have hNq2 : N ^ (q ^ 2) = L * (Y * Z) + 1 := by
          have h1 : N ^ q = L * Z ^ (q ^ 3) * Y + 1 := by
            rw [hN_unfold, hY1, hadd_q, one_pow, mul_pow, mul_pow, halg_q (lam j), hY1,
              ← pow_mul, show q ^ 2 * q = q ^ 3 by ring]
          calc
            N ^ (q ^ 2) = (N ^ q) ^ q := by rw [sq, pow_mul]
            _ = L * Z * Y + 1 := by
                  rw [h1, hadd_q, one_pow, mul_pow, mul_pow, halg_q (lam j), hY1, ← pow_mul,
                    show q ^ 3 * q = q ^ 4 by ring,
                    show Z ^ (q ^ 4) = Z from pow_card_pow_four hdim Z]
            _ = L * (Y * Z) + 1 := by ring
        refine ⟨?_, ?_⟩
        · simp only [M, frobSystemMatrix_castLE, frobSystemMatrix_col_eight,
            frobSystemMatrix_col_nine, Matrix.cons_val, ← hD_def, ← hN_def, ← hq_def]
          rw [hDN, show q ^ 2 + q + 1 = q ^ 2 + (q + 1) by ring, pow_add,
            mul_div_cancel_right₀ _ (pow_ne_zero _ hNj), hNq2]
        · simp only [M, frobSystemMatrix_castLE, frobSystemMatrix_col_eight,
            frobSystemMatrix_col_nine, Matrix.cons_val, ← hD_def, ← hN_def, ← hq_def]
          rw [hDN, hY1, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _ hNj), hNq2]
      · rw [mem_frobeniusPow_one_iff, ← hq_def] at hZ1
        have hZ2 : Z ^ (q ^ 2) = Z := by rw [sq, pow_mul, hZ1, hZ1]
        have hD_eq : D = L * Z * Y + 1 := by rw [hD_unfold, hZ2]
        have hN_eq : N = L * Z * Y ^ q + 1 := by rw [hN_unfold, hZ2]
        have hDq : D ^ q = N := by
          rw [hD_eq, hadd_q, one_pow, mul_pow, mul_pow, halg_q (lam j), hZ1, hN_eq]
        refine ⟨?_, ?_⟩
        · simp only [M, frobSystemMatrix_castLE, frobSystemMatrix_col_eight,
            frobSystemMatrix_col_nine, Matrix.cons_val, ← hD_def, ← hN_def, ← hq_def]
          have hNqp1 : N ^ (q + 1) = D ^ (q ^ 2 + q) := by
            rw [← hDq, ← pow_mul]; congr 1; ring
          have hne : D ^ (q ^ 2 + q) ≠ 0 := hNqp1 ▸ pow_ne_zero _ hNj
          rw [hNqp1, show q ^ 2 + q + 1 = (q ^ 2 + q) + 1 by ring, pow_add, pow_one,
            mul_div_cancel_left₀ _ hne, hD_eq]
          ring
        · simp only [M, frobSystemMatrix_castLE, frobSystemMatrix_col_eight,
            frobSystemMatrix_col_nine, Matrix.cons_val, ← hD_def, ← hN_def, ← hq_def]
          have hNq : N ^ q = D ^ (q ^ 2) := by rw [← hDq, ← pow_mul, ← sq]
          have hne : D ^ (q ^ 2) ≠ 0 := hNq ▸ pow_ne_zero _ hNj
          rw [hNq, pow_add, mul_div_cancel_left₀ _ hne, hDq, hN_eq]
          ring
    have hstep : ∀ i : Fin 10,
        M i (Fin.castLE (by decide) j) = L * M i 8 + M i 9 →
        M (frobRowPerm i) (Fin.castLE (by decide) j) =
          L * M (frobRowPerm i) 8 + M (frobRowPerm i) 9 := by
      intro i hi
      calc
        M (frobRowPerm i) (Fin.castLE (by decide) j)
            = (M i (Fin.castLE (by decide) j)) ^ q :=
                (frobSystemMatrix_pow_card hdim Y Z lam i _).symm
        _ = (L * M i 8 + M i 9) ^ q := by rw [hi]
        _ = L * M (frobRowPerm i) 8 + M (frobRowPerm i) 9 := by
              rw [hadd_q, mul_pow, halg_q (lam j),
                show (M i 8) ^ q = M (frobRowPerm i) 8 from
                  frobSystemMatrix_pow_card hdim Y Z lam i 8,
                show (M i 9) ^ q = M (frobRowPerm i) 9 from
                  frobSystemMatrix_pow_card hdim Y Z lam i 9]
    have h3 : M 3 (Fin.castLE (by decide) j) = L * M 3 8 + M 3 9 := by
      simpa [frobRowPerm_apply] using hstep 2 h26.1
    have h4 : M 4 (Fin.castLE (by decide) j) = L * M 4 8 + M 4 9 := by
      simpa [frobRowPerm_apply] using hstep 3 h3
    have h5 : M 5 (Fin.castLE (by decide) j) = L * M 5 8 + M 5 9 := by
      simpa [frobRowPerm_apply] using hstep 4 h4
    have h7 : M 7 (Fin.castLE (by decide) j) = L * M 7 8 + M 7 9 := by
      simpa [frobRowPerm_apply] using hstep 6 h26.2
    have h8 : M 8 (Fin.castLE (by decide) j) = L * M 8 8 + M 8 9 := by
      simpa [frobRowPerm_apply] using hstep 7 h7
    have h9 : M 9 (Fin.castLE (by decide) j) = L * M 9 8 + M 9 9 := by
      simpa [frobRowPerm_apply] using hstep 8 h8
    intro i
    fin_cases i
    · simp [M]
    · simp [M]
    · exact h26.1
    · exact h3
    · exact h4
    · exact h5
    · exact h26.2
    · exact h7
    · exact h8
    · exact h9
  apply le_antisymm
  · rw [Matrix.rank_eq_finrank_span_cols]
    have hsub : Set.range M.col ⊆ Submodule.span E (Set.range ![M.col 8, M.col 9]) := by
      rintro _ ⟨k, rfl⟩
      by_cases hk : k.val < 8
      · let j : Fin 8 := ⟨k.val, hk⟩
        have hk_eq : k = Fin.castLE (by decide) j := Fin.ext rfl
        have hcol : M.col k = algebraMap F E (lam j) • M.col 8 + M.col 9 := by
          ext i
          simp only [Matrix.col, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk_eq]
          exact hcol_rel j i
        rw [hcol]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.subset_span ⟨1, rfl⟩)
      · have hk89 : k = 8 ∨ k = 9 := by omega
        rcases hk89 with rfl | rfl
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.subset_span ⟨1, rfl⟩
    exact (Submodule.finrank_mono (Submodule.span_le.mpr hsub)).trans
      ((finrank_range_le_card ![M.col 8, M.col 9]).trans (by simp))
  · let S₂ : Matrix (Fin 2) (Fin 2) E := M.submatrix ![0, 1] ![8, 9]
    have hli : LinearIndependent E S₂.row := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 : (∑ r : Fin 2, g r • S₂.row r) 0 = 0 := by rw [hg]; rfl
      have h1 : (∑ r : Fin 2, g r • S₂.row r) 1 = 0 := by rw [hg]; rfl
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, S₂, Matrix.row,
        Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        M, frobSystemMatrix_col_eight, frobSystemMatrix_col_nine] at h0 h1
      fin_cases i <;> simp_all
    calc
      2 = Fintype.card (Fin 2) := by simp
      _ = S₂.rank := (LinearIndependent.rank_matrix hli).symm
      _ ≤ M.rank := Matrix.rank_submatrix_le M ![0, 1] ![8, 9]

/-- First branch of the rank classification using non-proportionality instead of explicit
denominator non-vanishing: if `Y` or `Z` lies in `frobeniusPow F E 1`, while `Y` and `Z` do not
both lie in `frobeniusPow F E 1`, then `(frobSystemMatrix F Y Z lam).rank = 2`. -/
theorem thm_ranghi_R1_of_not_both {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hdim : Module.finrank F E = 4) {Y Z : E} {lam : Fin 8 → F}
    (hnotboth : ¬ (Y ∈ IntermediateField.frobeniusPow F E 1 ∧
      Z ∈ IntermediateField.frobeniusPow F E 1))
    (hR1 : Y ∈ IntermediateField.frobeniusPow F E 1 ∨
      Z ∈ IntermediateField.frobeniusPow F E 1) :
    (frobSystemMatrix F Y Z lam).rank = 2 :=
  thm_ranghi_R1 hdim hR1 fun j ↦ stepOneN_ne_zero_of_R1 (lam j) hnotboth hR1

private lemma rank_eq_six_of_frob_cauchy {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hdim : Module.finrank F E = 4) {Y Z : E} {lam : Fin 8 → F}
    {p0 : E} (hp2 : p0 ∉ IntermediateField.frobeniusPow F E 2)
    {s : Fin 8 → E} (hs_inj : Function.Injective s) (hs0 : ∀ j, s j ≠ 0)
    (hs_frob : ∀ j, (s j) ^ Fintype.card F = s j)
    {c0 : E} (hc0 : c0 ≠ 0)
    (hrow2 : ∀ j : Fin 8,
      frobSystemMatrix F Y Z lam 2 (Fin.castLE (by decide) j) -
        frobSystemMatrix F Y Z lam 0 (Fin.castLE (by decide) j) -
        frobSystemMatrix F Y Z lam 2 8 *
          frobSystemMatrix F Y Z lam 1 (Fin.castLE (by decide) j) =
        c0 * (s j / (s j + p0)))
    (hrow6 :
      (∃ c6 : E, ∀ j : Fin 8,
        frobSystemMatrix F Y Z lam 6 (Fin.castLE (by decide) j) -
          frobSystemMatrix F Y Z lam 0 (Fin.castLE (by decide) j) -
          frobSystemMatrix F Y Z lam 6 8 *
            frobSystemMatrix F Y Z lam 1 (Fin.castLE (by decide) j) =
          c6 * (s j / (s j + p0))) ∨
      (∃ c6 : E, ∀ j : Fin 8,
        frobSystemMatrix F Y Z lam 6 (Fin.castLE (by decide) j) -
          frobSystemMatrix F Y Z lam 0 (Fin.castLE (by decide) j) -
          frobSystemMatrix F Y Z lam 6 8 *
            frobSystemMatrix F Y Z lam 1 (Fin.castLE (by decide) j) =
          c6 * (s j / (s j + p0 ^ Fintype.card F)))) :
    (frobSystemMatrix F Y Z lam).rank = 6 := by
  obtain ⟨_, _, hinjP⟩ := not_mem_frobeniusPow_two_orbit hdim hp2
  set q := Fintype.card F with hq_def
  set M := frobSystemMatrix F Y Z lam
  have hadd_q (a b : E) : (a + b) ^ q = a ^ q + b ^ q := add_pow_card F a b
  have hsub_q (a b : E) : (a - b) ^ q = a ^ q - b ^ q := sub_pow_card F a b
  have hneg_q (a : E) : (-a) ^ q = -a ^ q := neg_pow_card F a
  let p : Fin 4 → E := ![p0, p0 ^ q, p0 ^ (q ^ 2), p0 ^ (q ^ 3)]
  have hinjP' : Function.Injective p := hinjP
  have hp04 : p0 ^ (q ^ 4) = p0 := pow_card_pow_four hdim p0
  have hp_frob : (p 0) ^ q = p 1 ∧ (p 1) ^ q = p 2 ∧ (p 2) ^ q = p 3 ∧ (p 3) ^ q = p 0 :=
    ⟨rfl, by simp [p, ← pow_mul, ← sq],
     by simp [p, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring],
     by simp [p, ← pow_mul, show q ^ 3 * q = q ^ 4 by ring, hp04]⟩
  have hsp : ∀ (j : Fin 8) (r : Fin 4), s j + p r ≠ 0 := by
    intro j r h0
    have hpr : p r = -s j := by linear_combination h0
    have hf : (p r) ^ q = p r := by rw [hpr, hneg_q, hs_frob j]
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr with rfl | rfl | rfl | rfl
    · exact absurd (hinjP' (hf.symm.trans hp_frob.1)) (by decide)
    · exact absurd (hinjP' (hf.symm.trans hp_frob.2.1)) (by decide)
    · exact absurd (hinjP' (hf.symm.trans hp_frob.2.2.1)) (by decide)
    · exact absurd (hinjP' (hf.symm.trans hp_frob.2.2.2)) (by decide)
  let c : Fin 4 → E := ![c0, c0 ^ q, (c0 ^ q) ^ q, ((c0 ^ q) ^ q) ^ q]
  have hc_ne : ∀ r : Fin 4, c r ≠ 0 := by
    intro r
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr with rfl | rfl | rfl | rfl
    · exact hc0
    · exact pow_ne_zero _ hc0
    · exact pow_ne_zero _ (pow_ne_zero _ hc0)
    · exact pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hc0))
  have hrow_frob : ∀ (i k : Fin 10),
      (M i k - M 0 k - M i 8 * M 1 k) ^ q =
        M (frobRowPerm i) k - M 0 k - M (frobRowPerm i) 8 * M 1 k := by
    intro i k
    rw [hsub_q, hsub_q, mul_pow,
      show (M i k) ^ q = M (frobRowPerm i) k from frobSystemMatrix_pow_card hdim Y Z lam i k,
      show (M 0 k) ^ q = M (frobRowPerm 0) k from frobSystemMatrix_pow_card hdim Y Z lam 0 k,
      show (M i 8) ^ q = M (frobRowPerm i) 8 from frobSystemMatrix_pow_card hdim Y Z lam i 8,
      show (M 1 k) ^ q = M (frobRowPerm 1) k from frobSystemMatrix_pow_card hdim Y Z lam 1 k]
    simp only [frobRowPerm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hrow3 : ∀ j : Fin 8,
      M 3 (Fin.castLE (by decide) j) - M 0 (Fin.castLE (by decide) j) -
        M 3 8 * M 1 (Fin.castLE (by decide) j) = c 1 * (s j / (s j + p 1)) := by
    intro j
    calc
      M 3 (Fin.castLE (by decide) j) - M 0 (Fin.castLE (by decide) j) -
          M 3 8 * M 1 (Fin.castLE (by decide) j)
          = (M 2 (Fin.castLE (by decide) j) - M 0 (Fin.castLE (by decide) j) -
              M 2 8 * M 1 (Fin.castLE (by decide) j)) ^ q := by
            simpa [frobRowPerm_apply] using (hrow_frob 2 _).symm
      _ = (c0 * (s j / (s j + p 0))) ^ q := by rw [hrow2 j]; rfl
      _ = c 1 * (s j / (s j + p 1)) := by
            rw [mul_pow, div_pow, hadd_q, hs_frob j, hp_frob.1]; rfl
  have hrow4 : ∀ j : Fin 8,
      M 4 (Fin.castLE (by decide) j) - M 0 (Fin.castLE (by decide) j) -
        M 4 8 * M 1 (Fin.castLE (by decide) j) = c 2 * (s j / (s j + p 2)) := by
    intro j
    calc
      M 4 (Fin.castLE (by decide) j) - M 0 (Fin.castLE (by decide) j) -
          M 4 8 * M 1 (Fin.castLE (by decide) j)
          = (M 3 (Fin.castLE (by decide) j) - M 0 (Fin.castLE (by decide) j) -
              M 3 8 * M 1 (Fin.castLE (by decide) j)) ^ q := by
            simpa [frobRowPerm_apply] using (hrow_frob 3 _).symm
      _ = (c 1 * (s j / (s j + p 1))) ^ q := by rw [hrow3 j]
      _ = c 2 * (s j / (s j + p 2)) := by
            rw [mul_pow, div_pow, hadd_q, hs_frob j, hp_frob.2.1]; rfl
  have hrow5 : ∀ j : Fin 8,
      M 5 (Fin.castLE (by decide) j) - M 0 (Fin.castLE (by decide) j) -
        M 5 8 * M 1 (Fin.castLE (by decide) j) = c 3 * (s j / (s j + p 3)) := by
    intro j
    calc
      M 5 (Fin.castLE (by decide) j) - M 0 (Fin.castLE (by decide) j) -
          M 5 8 * M 1 (Fin.castLE (by decide) j)
          = (M 4 (Fin.castLE (by decide) j) - M 0 (Fin.castLE (by decide) j) -
              M 4 8 * M 1 (Fin.castLE (by decide) j)) ^ q := by
            simpa [frobRowPerm_apply] using (hrow_frob 4 _).symm
      _ = (c 2 * (s j / (s j + p 2))) ^ q := by rw [hrow4 j]
      _ = c 3 * (s j / (s j + p 3)) := by
            rw [mul_pow, div_pow, hadd_q, hs_frob j, hp_frob.2.2.1]; rfl
  let W₆ := Submodule.span E
    (Set.range (fun r : Fin 6 ↦ M.row (Fin.castLE (by decide) r)))
  have hmem_base : ∀ r : Fin 6, M.row (Fin.castLE (by decide) r) ∈ W₆ :=
    fun r ↦ Submodule.subset_span ⟨r, rfl⟩
  have hmem_of_rel : ∀ (a b : Fin 10) (hb : b.val < 6) (α : E),
      (∀ k : Fin 10, M a k - M 0 k - M a 8 * M 1 k = α * (M b k - M 0 k - M b 8 * M 1 k)) →
      M.row a ∈ W₆ := by
    intro a b hb α hab
    let b' : Fin 6 := ⟨b.val, hb⟩
    have hb_eq : b = Fin.castLE (by decide) b' := Fin.ext rfl
    have hrow_eq : M.row a = (1 - α) • M.row 0 + (M a 8 - α * M b 8) • M.row 1 +
        α • M.row (Fin.castLE (by decide) b') := by
      ext k
      have hk := hab k
      simp only [Matrix.row, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hb_eq]
      linear_combination hk
    rw [hrow_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hmem_base 0)) (Submodule.smul_mem _ _ (hmem_base 1)))
      (Submodule.smul_mem _ _ (hmem_base b'))
  have hrel_step : ∀ (a b : Fin 10) (α : E),
      (∀ k : Fin 10, M a k - M 0 k - M a 8 * M 1 k = α * (M b k - M 0 k - M b 8 * M 1 k)) →
      ∀ k : Fin 10, M (frobRowPerm a) k - M 0 k - M (frobRowPerm a) 8 * M 1 k =
        (α ^ q) * (M (frobRowPerm b) k - M 0 k - M (frobRowPerm b) 8 * M 1 k) := by
    intro a b α hab k
    rw [← hrow_frob a k, ← hrow_frob b k, hab k, mul_pow]
  have h6789 : M.row 6 ∈ W₆ ∧ M.row 7 ∈ W₆ ∧ M.row 8 ∈ W₆ ∧ M.row 9 ∈ W₆ := by
    rcases hrow6 with ⟨c6, h6⟩ | ⟨c6, h6⟩
    · have hrel62 : ∀ k : Fin 10,
          M 6 k - M 0 k - M 6 8 * M 1 k = (c6 / c0) * (M 2 k - M 0 k - M 2 8 * M 1 k) := by
        intro k
        by_cases hk : k.val < 8
        · let j : Fin 8 := ⟨k.val, hk⟩
          have hk_eq : k = Fin.castLE (by decide) j := Fin.ext rfl
          rw [hk_eq, h6 j, hrow2 j]; field_simp
        · have hk89 : k = 8 ∨ k = 9 := by omega
          rcases hk89 with rfl | rfl <;> simp [M]
      have hrel73 : ∀ k : Fin 10,
          M 7 k - M 0 k - M 7 8 * M 1 k = (c6 / c0) ^ q * (M 3 k - M 0 k - M 3 8 * M 1 k) := by
        intro k; simpa [frobRowPerm_apply] using hrel_step 6 2 (c6 / c0) hrel62 k
      have hrel84 : ∀ k : Fin 10,
          M 8 k - M 0 k - M 8 8 * M 1 k =
            ((c6 / c0) ^ q) ^ q * (M 4 k - M 0 k - M 4 8 * M 1 k) := by
        intro k; simpa [frobRowPerm_apply] using hrel_step 7 3 ((c6 / c0) ^ q) hrel73 k
      have hrel95 : ∀ k : Fin 10,
          M 9 k - M 0 k - M 9 8 * M 1 k =
            (((c6 / c0) ^ q) ^ q) ^ q * (M 5 k - M 0 k - M 5 8 * M 1 k) := by
        intro k; simpa [frobRowPerm_apply] using hrel_step 8 4 (((c6 / c0) ^ q) ^ q) hrel84 k
      exact ⟨hmem_of_rel 6 2 (by decide) _ hrel62, hmem_of_rel 7 3 (by decide) _ hrel73,
        hmem_of_rel 8 4 (by decide) _ hrel84, hmem_of_rel 9 5 (by decide) _ hrel95⟩
    · have hrel63 : ∀ k : Fin 10,
          M 6 k - M 0 k - M 6 8 * M 1 k = (c6 / c 1) * (M 3 k - M 0 k - M 3 8 * M 1 k) := by
        intro k
        by_cases hk : k.val < 8
        · let j : Fin 8 := ⟨k.val, hk⟩
          have hk_eq : k = Fin.castLE (by decide) j := Fin.ext rfl
          have hc1 : c 1 ≠ 0 := hc_ne 1
          rw [hk_eq, h6 j, hrow3 j]; change c6 * _ = (c6 / c 1) * (c 1 * (s j / (s j + p0 ^ q)))
          field_simp
        · have hk89 : k = 8 ∨ k = 9 := by omega
          rcases hk89 with rfl | rfl <;> simp [M]
      have hrel74 : ∀ k : Fin 10,
          M 7 k - M 0 k - M 7 8 * M 1 k = (c6 / c 1) ^ q * (M 4 k - M 0 k - M 4 8 * M 1 k) := by
        intro k; simpa [frobRowPerm_apply] using hrel_step 6 3 (c6 / c 1) hrel63 k
      have hrel85 : ∀ k : Fin 10,
          M 8 k - M 0 k - M 8 8 * M 1 k =
            ((c6 / c 1) ^ q) ^ q * (M 5 k - M 0 k - M 5 8 * M 1 k) := by
        intro k; simpa [frobRowPerm_apply] using hrel_step 7 4 ((c6 / c 1) ^ q) hrel74 k
      have hrel92 : ∀ k : Fin 10,
          M 9 k - M 0 k - M 9 8 * M 1 k =
            (((c6 / c 1) ^ q) ^ q) ^ q * (M 2 k - M 0 k - M 2 8 * M 1 k) := by
        intro k; simpa [frobRowPerm_apply] using hrel_step 8 5 (((c6 / c 1) ^ q) ^ q) hrel85 k
      exact ⟨hmem_of_rel 6 3 (by decide) _ hrel63, hmem_of_rel 7 4 (by decide) _ hrel74,
        hmem_of_rel 8 5 (by decide) _ hrel85, hmem_of_rel 9 2 (by decide) _ hrel92⟩
  apply le_antisymm
  · rw [Matrix.rank_eq_finrank_span_row]
    have hsub : Set.range M.row ⊆ W₆ := by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hmem_base 0
      · exact hmem_base 1
      · exact hmem_base 2
      · exact hmem_base 3
      · exact hmem_base 4
      · exact hmem_base 5
      · exact h6789.1
      · exact h6789.2.1
      · exact h6789.2.2.1
      · exact h6789.2.2.2
    exact (Submodule.finrank_mono (Submodule.span_le.mpr hsub)).trans
      ((finrank_range_le_card (fun r : Fin 6 ↦ M.row (Fin.castLE (by decide) r))).trans (by simp))
  · let colIdx : Fin 6 → Fin 10 := ![4, 5, 6, 7, 8, 9]
    let S₆ : Matrix (Fin 6) (Fin 6) E := M.submatrix (Fin.castLE (by decide)) colIdx
    let x : Fin 4 → E := fun k ↦ s ⟨4 + k.val, by omega⟩
    have hx_inj : Function.Injective x := fun k₁ k₂ hk ↦ by
      have h := hs_inj hk
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    have hcauchy : ∀ (r k : Fin 4),
        M ⟨2 + r.val, by omega⟩ ⟨4 + k.val, by omega⟩ - M 0 ⟨4 + k.val, by omega⟩ -
          M ⟨2 + r.val, by omega⟩ 8 * M 1 ⟨4 + k.val, by omega⟩ =
          c r * (x k / (x k + p r)) := by
      intro r k
      let j : Fin 8 := ⟨4 + k.val, by omega⟩
      have hj_eq : (⟨4 + k.val, by omega⟩ : Fin 10) = Fin.castLE (by decide) j := Fin.ext rfl
      fin_cases r
      · exact hj_eq ▸ hrow2 j
      · exact hj_eq ▸ hrow3 j
      · exact hj_eq ▸ hrow4 j
      · exact hj_eq ▸ hrow5 j
    have hli : LinearIndependent E S₆.row := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsplit : ∀ col : Fin 6,
          (∑ u : Fin 6, g u • S₆.row u) col =
            (g 0 + ∑ r : Fin 4, g ⟨2 + r.val, by omega⟩) * S₆ 0 col +
            (g 1 + ∑ r : Fin 4, g ⟨2 + r.val, by omega⟩ * M ⟨2 + r.val, by omega⟩ 8) * S₆ 1 col +
            ∑ r : Fin 4, g ⟨2 + r.val, by omega⟩ *
              (S₆ ⟨2 + r.val, by omega⟩ col - S₆ 0 col -
                M ⟨2 + r.val, by omega⟩ 8 * S₆ 1 col) := by
        intro col
        simp only [Fin.sum_univ_six, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.row]
        change g 0 * S₆ 0 col + g 1 * S₆ 1 col + g 2 * S₆ 2 col + g 3 * S₆ 3 col +
            g 4 * S₆ 4 col + g 5 * S₆ 5 col =
          (g 0 + (g 2 + g 3 + g 4 + g 5)) * S₆ 0 col +
          (g 1 + (g 2 * M 2 8 + g 3 * M 3 8 + g 4 * M 4 8 + g 5 * M 5 8)) * S₆ 1 col +
          (g 2 * (S₆ 2 col - S₆ 0 col - M 2 8 * S₆ 1 col) +
            g 3 * (S₆ 3 col - S₆ 0 col - M 3 8 * S₆ 1 col) +
            g 4 * (S₆ 4 col - S₆ 0 col - M 4 8 * S₆ 1 col) +
            g 5 * (S₆ 5 col - S₆ 0 col - M 5 8 * S₆ 1 col))
        ring
      have hg0_sum : g 0 + ∑ r : Fin 4, g ⟨2 + r.val, by omega⟩ = 0 := by
        have h5 : (∑ u : Fin 6, g u • S₆.row u) 5 = 0 := by rw [hg]; rfl
        rw [hsplit 5] at h5
        have hd5 : ∀ r : Fin 4,
            S₆ ⟨2 + r.val, by omega⟩ 5 - S₆ 0 5 - M ⟨2 + r.val, by omega⟩ 8 * S₆ 1 5 = 0 := by
          intro r; fin_cases r <;> simp [S₆, colIdx, M]
        have h05 : S₆ 0 5 = 1 := by simp [S₆, colIdx, M]
        have h15 : S₆ 1 5 = 0 := by simp [S₆, colIdx, M]
        simp only [hd5, mul_zero, Finset.sum_const_zero, add_zero] at h5
        rwa [h05, h15, mul_one, mul_zero, add_zero] at h5
      have hg1_sum :
          g 1 + ∑ r : Fin 4, g ⟨2 + r.val, by omega⟩ * M ⟨2 + r.val, by omega⟩ 8 = 0 := by
        have h4 : (∑ u : Fin 6, g u • S₆.row u) 4 = 0 := by rw [hg]; rfl
        rw [hsplit 4] at h4
        have hd4 : ∀ r : Fin 4,
            S₆ ⟨2 + r.val, by omega⟩ 4 - S₆ 0 4 - M ⟨2 + r.val, by omega⟩ 8 * S₆ 1 4 = 0 := by
          intro r; fin_cases r <;> simp [S₆, colIdx, M]
        have h04 : S₆ 0 4 = 0 := by simp [S₆, colIdx, M]
        have h14 : S₆ 1 4 = 1 := by simp [S₆, colIdx, M]
        simp only [hd4, mul_zero, Finset.sum_const_zero, add_zero] at h4
        rwa [h04, h14, mul_zero, mul_one, zero_add] at h4
      have hcauchy_sum : ∀ k : Fin 4,
          ∑ r : Fin 4, (g ⟨2 + r.val, by omega⟩ * c r) / (x k + p r) = 0 := by
        intro k
        have hk_col : colIdx ⟨k.val, by omega⟩ = ⟨4 + k.val, by omega⟩ := by fin_cases k <;> rfl
        have hk : (∑ u : Fin 6, g u • S₆.row u) ⟨k.val, by omega⟩ = 0 := by rw [hg]; rfl
        rw [hsplit ⟨k.val, by omega⟩, hg0_sum, hg1_sum, zero_mul, zero_mul, zero_add,
          zero_add] at hk
        have hterm : ∀ r : Fin 4,
            g ⟨2 + r.val, by omega⟩ *
              (S₆ ⟨2 + r.val, by omega⟩ ⟨k.val, by omega⟩ - S₆ 0 ⟨k.val, by omega⟩ -
                M ⟨2 + r.val, by omega⟩ 8 * S₆ 1 ⟨k.val, by omega⟩) =
              x k * ((g ⟨2 + r.val, by omega⟩ * c r) / (x k + p r)) := by
          intro r
          change g ⟨2 + r.val, by omega⟩ *
            (M ⟨2 + r.val, by omega⟩ (colIdx ⟨k.val, by omega⟩) -
              M 0 (colIdx ⟨k.val, by omega⟩) -
              M ⟨2 + r.val, by omega⟩ 8 * M 1 (colIdx ⟨k.val, by omega⟩)) = _
          rw [hk_col, hcauchy r k]; ring
        simp only [hterm, ← Finset.mul_sum] at hk
        exact (mul_eq_zero.mp hk).resolve_left (hs0 ⟨4 + k.val, by omega⟩)
      have hu0 := cauchy_four_eq_zero hx_inj hinjP' (fun k r ↦ hsp ⟨4 + k.val, by omega⟩ r)
        hcauchy_sum
      have hg25 : ∀ r : Fin 4, g ⟨2 + r.val, by omega⟩ = 0 := fun r ↦
        (mul_eq_zero.mp (hu0 r)).resolve_right (hc_ne r)
      have hg0 : g 0 = 0 := by simpa [hg25] using hg0_sum
      have hg1 : g 1 = 0 := by simpa [hg25] using hg1_sum
      intro i
      fin_cases i
      · exact hg0
      · exact hg1
      · exact hg25 0
      · exact hg25 1
      · exact hg25 2
      · exact hg25 3
    calc
      6 = Fintype.card (Fin 6) := by simp
      _ = S₆.rank := (LinearIndependent.rank_matrix hli).symm
      _ ≤ M.rank := Matrix.rank_submatrix_le M (Fin.castLE (by decide)) colIdx

/-- Second branch of the rank classification: over a degree-four finite-field extension `E / F`,
if `lam : Fin 8 → F` is injective with all entries nonzero, `Y ∉ frobeniusPow F E 2`, and
`Z = ρ Y^{q + 1}` for a unit `ρ : Fˣ`, then `(frobSystemMatrix F Y Z lam).rank = 6`. -/
theorem thm_ranghi_R2 {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) {lam : Fin 8 → F}
    (hlam_inj : Function.Injective lam) (hlam_ne : ∀ j : Fin 8, lam j ≠ 0)
    {Y Z : E} (hY2 : Y ∉ IntermediateField.frobeniusPow F E 2)
    (hZ : ∃ ρ : Fˣ, Z = algebraMap F E (ρ : F) * Y ^ (Fintype.card F + 1)) :
    (frobSystemMatrix F Y Z lam).rank = 6 := by
  rcases hZ with ⟨ρ, hZ_def⟩
  obtain ⟨hY0, _, hinjY⟩ := not_mem_frobeniusPow_two_orbit hdim hY2
  set q := Fintype.card F with hq_def
  have hadd_q (a b : E) : (a + b) ^ q = a ^ q + b ^ q := add_pow_card F a b
  have hneg_q (a : E) : (-a) ^ q = -a ^ q := neg_pow_card F a
  have halg_q (c : F) : (algebraMap F E c) ^ q = algebraMap F E c := algebraMap_pow_card c
  have hY4 : Y ^ (q ^ 4) = Y := pow_card_pow_four hdim Y
  let y1 := Y ^ q; let y2 := Y ^ (q ^ 2); let y3 := Y ^ (q ^ 3)
  let orbY : Fin 4 → E := ![Y, y1, y2, y3]
  have horbY : Function.Injective orbY := hinjY
  have hy1 : y1 ≠ 0 := pow_ne_zero _ hY0
  have hy2 : y2 ≠ 0 := pow_ne_zero _ hY0
  have hy3 : y3 ≠ 0 := pow_ne_zero _ hY0
  let R : E := algebraMap F E (ρ : F)
  have hR0 : R ≠ 0 := by simp [R]
  let prodY : E := Y * y1 * y2 * y3
  have hprodY0 : prodY ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hY0 hy1) hy2) hy3
  have hprodYq : prodY ^ q = prodY := by
    simp only [prodY, y1, y2, y3, mul_pow, ← pow_mul]
    rw [show q * q = q ^ 2 by ring, show q ^ 2 * q = q ^ 3 by ring,
      show q ^ 3 * q = q ^ 4 by ring, hY4]
    ring
  let s : Fin 8 → E := fun j ↦ algebraMap F E (lam j) * R * prodY
  have hs_inj : Function.Injective s := fun j₁ j₂ h ↦
    hlam_inj ((algebraMap F E).injective (mul_right_cancel₀ hR0 (mul_right_cancel₀ hprodY0 h)))
  have hs0 : ∀ j, s j ≠ 0 := fun j ↦
    mul_ne_zero (mul_ne_zero (by simpa using hlam_ne j) hR0) hprodY0
  have hsfrob : ∀ j, (s j) ^ q = s j := fun j ↦ by
    simp only [s, mul_pow, R, halg_q, hprodYq]
  have hsY : ∀ j : Fin 8, s j + Y ≠ 0 := fun j h0 ↦ by
    have hYq : Y ^ q = Y := by
      have h : Y = -s j := by linear_combination h0
      rw [h, hneg_q, hsfrob j]
    exact absurd (horbY (show orbY 1 = orbY 0 from hYq)) (by decide)
  have hsy1 : ∀ j : Fin 8, s j + y1 ≠ 0 := fun j h0 ↦ by
    have hy1q : y1 ^ q = y1 := by
      have h : y1 = -s j := by linear_combination h0
      rw [h, hneg_q, hsfrob j]
    have h21 : y2 = y1 := by simpa [y1, y2, ← pow_mul, ← sq] using hy1q
    exact absurd (horbY (show orbY 2 = orbY 1 from h21)) (by decide)
  have hZ_eq : Z = R * Y * y1 := by rw [hZ_def, pow_add, pow_one]; dsimp only [y1]; ring
  have hZ2_eq : Z ^ (q ^ 2) = R * y2 * y3 := by
    have hρ2 : R ^ (q ^ 2) = R := by rw [sq, pow_mul, halg_q, halg_q]
    rw [hZ_def, mul_pow, hρ2, ← pow_mul,
      show (q + 1) * q ^ 2 = q ^ 3 + q ^ 2 by ring, pow_add]
    dsimp only [y2, y3]
    ring
  have hD : ∀ j, stepOneD F Y Z (lam j) = (s j + y1) / y1 := fun j ↦ by
    rw [stepOneD_apply, ← hq_def, hZ2_eq]; simp only [s, prodY]; field_simp
  have hN : ∀ j, stepOneN F Y Z (lam j) = (s j + Y) / Y := fun j ↦ by
    rw [stepOneN_apply, ← hq_def, hZ2_eq]; simp only [s, prodY, y1]; field_simp
  have hDq : ∀ j, stepOneD F Y Z (lam j) ^ q = (s j + y2) / y2 := fun j ↦ by
    rw [hD j, div_pow, hadd_q, hsfrob j]; simp [y1, y2, ← pow_mul, ← sq]
  have hDq2 : ∀ j, stepOneD F Y Z (lam j) ^ (q ^ 2) = (s j + y3) / y3 := fun j ↦ by
    rw [sq, pow_mul, hDq j, div_pow, hadd_q, hsfrob j]
    simp [y2, y3, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring]
  have hNq : ∀ j, stepOneN F Y Z (lam j) ^ q = (s j + y1) / y1 := fun j ↦ by
    rw [hN j, div_pow, hadd_q, hsfrob j]
  have hlam_s2 : ∀ j, Y * Z * algebraMap F E (lam j) = s j * Y / (y2 * y3) := fun j ↦ by
    rw [hZ_eq]; simp only [s, prodY]; field_simp
  have hlam_s6 : ∀ j, y1 * Z * algebraMap F E (lam j) = s j * y1 / (y2 * y3) := fun j ↦ by
    rw [hZ_eq]; simp only [s, prodY]; field_simp
  let c0 : E := -(Y - y2) * (Y - y3) / (y2 * y3)
  let c6 : E := -(y1 - y2) * (y1 - y3) / (y2 * y3)
  have hc0 : c0 ≠ 0 := div_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr fun h ↦
      absurd (horbY (show orbY 0 = orbY 2 from h)) (by decide)))
      (sub_ne_zero.mpr fun h ↦
        absurd (horbY (show orbY 0 = orbY 3 from h)) (by decide)))
    (mul_ne_zero hy2 hy3)
  refine rank_eq_six_of_frob_cauchy hdim hY2 hs_inj hs0 hsfrob hc0 (fun j ↦ ?_)
    (Or.inr ⟨c6, fun j ↦ ?_⟩)
  · simp only [frobSystemMatrix_castLE, frobSystemMatrix_col_eight, Matrix.cons_val, ← hq_def]
    rw [pow_add, pow_add, pow_one, hDq2 j, hDq j, hD j, pow_add, pow_one, hNq j, hN j, hlam_s2 j]
    have hsYj := hsY j
    have hsy1j := hsy1 j
    dsimp only [c0]; field_simp; ring
  · simp only [frobSystemMatrix_castLE, frobSystemMatrix_col_eight, Matrix.cons_val, ← hq_def]
    rw [pow_add, hDq2 j, hDq j, hNq j]
    change _ - _ - y1 * Z * algebraMap F E (lam j) = c6 * (s j / (s j + y1))
    rw [hlam_s6 j]
    have hsy1j := hsy1 j
    dsimp only [c6]; field_simp; ring

/-- Third branch of the rank classification: over a degree-four finite-field extension `E / F`,
if `lam : Fin 8 → F` is injective with all entries nonzero, `Z ∉ frobeniusPow F E 2`, and
`Y = ρ / Z^{q^2 + q}` for a unit `ρ : Fˣ`, then `(frobSystemMatrix F Y Z lam).rank = 6`. -/
theorem thm_ranghi_R3 {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) {lam : Fin 8 → F}
    (hlam_inj : Function.Injective lam) (hlam_ne : ∀ j : Fin 8, lam j ≠ 0)
    {Y Z : E} (hZ2 : Z ∉ IntermediateField.frobeniusPow F E 2)
    (hY : ∃ ρ : Fˣ, Y = algebraMap F E (ρ : F) / Z ^ (Fintype.card F ^ 2 + Fintype.card F)) :
    (frobSystemMatrix F Y Z lam).rank = 6 := by
  rcases hY with ⟨ρ, hY_def⟩
  obtain ⟨hZ0, _, hinjZ⟩ := not_mem_frobeniusPow_two_orbit hdim hZ2
  set q := Fintype.card F with hq_def
  have hadd_q (a b : E) : (a + b) ^ q = a ^ q + b ^ q := add_pow_card F a b
  have hneg_q (a : E) : (-a) ^ q = -a ^ q := neg_pow_card F a
  have halg_q (c : F) : (algebraMap F E c) ^ q = algebraMap F E c := algebraMap_pow_card c
  have hZ4 : Z ^ (q ^ 4) = Z := pow_card_pow_four hdim Z
  let z1 := Z ^ q; let z2 := Z ^ (q ^ 2); let z3 := Z ^ (q ^ 3)
  let orbZ : Fin 4 → E := ![Z, z1, z2, z3]
  have horbZ : Function.Injective orbZ := hinjZ
  have hz1 : z1 ≠ 0 := pow_ne_zero _ hZ0
  have hz2 : z2 ≠ 0 := pow_ne_zero _ hZ0
  have hz3 : z3 ≠ 0 := pow_ne_zero _ hZ0
  let R : E := algebraMap F E (ρ : F)
  have hR0 : R ≠ 0 := by simp [R]
  let t : Fin 8 → E := fun j ↦ algebraMap F E (lam j) * R
  have ht_inj : Function.Injective t := fun j₁ j₂ h ↦
    hlam_inj ((algebraMap F E).injective (mul_right_cancel₀ hR0 h))
  have ht0 : ∀ j, t j ≠ 0 := fun j ↦ mul_ne_zero (by simpa using hlam_ne j) hR0
  have htfrob : ∀ j, (t j) ^ q = t j := fun j ↦ by
    simp only [t, mul_pow, R, halg_q]
  have htZ : ∀ j : Fin 8, t j + Z ≠ 0 := fun j h0 ↦ by
    have hZq : Z ^ q = Z := by
      have h : Z = -t j := by linear_combination h0
      rw [h, hneg_q, htfrob j]
    exact absurd (horbZ (show orbZ 1 = orbZ 0 from hZq)) (by decide)
  have htz3 : ∀ j : Fin 8, t j + z3 ≠ 0 := fun j h0 ↦ by
    have hz3q : z3 ^ q = z3 := by
      have h : z3 = -t j := by linear_combination h0
      rw [h, hneg_q, htfrob j]
    have h03 : Z = z3 := by
      simpa [z3, ← pow_mul, show q ^ 3 * q = q ^ 4 by ring, hZ4] using hz3q
    exact absurd (horbZ (show orbZ 0 = orbZ 3 from h03)) (by decide)
  have hY_eq : Y = R / (z2 * z1) := by rw [hY_def]; simp [R, z1, z2, pow_add]
  have hYq_eq : Y ^ q = R / (z3 * z2) := by
    rw [hY_eq, div_pow, mul_pow, halg_q (ρ : F)]
    simp [R, z1, z2, z3, ← pow_mul, ← sq, show q ^ 2 * q = q ^ 3 by ring]
  have hD : ∀ j, stepOneD F Y Z (lam j) = (t j + z1) / z1 := fun j ↦ by
    rw [stepOneD_apply, ← hq_def, hY_eq]; change algebraMap F E (lam j) * z2 * _ + 1 = _
    simp only [t]; field_simp
  have hN : ∀ j, stepOneN F Y Z (lam j) = (t j + z3) / z3 := fun j ↦ by
    rw [stepOneN_apply, ← hq_def, hYq_eq]; change algebraMap F E (lam j) * z2 * _ + 1 = _
    simp only [t]; field_simp
  have hDq : ∀ j, stepOneD F Y Z (lam j) ^ q = (t j + z2) / z2 := fun j ↦ by
    rw [hD j, div_pow, hadd_q, htfrob j]; simp [z1, z2, ← pow_mul, ← sq]
  have hDq2 : ∀ j, stepOneD F Y Z (lam j) ^ (q ^ 2) = (t j + z3) / z3 := fun j ↦ by
    rw [sq, pow_mul, hDq j, div_pow, hadd_q, htfrob j]
    simp [z2, z3, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring]
  have hNq : ∀ j, stepOneN F Y Z (lam j) ^ q = (t j + Z) / Z := fun j ↦ by
    rw [hN j, div_pow, hadd_q, htfrob j]
    simp [z3, ← pow_mul, show q ^ 3 * q = q ^ 4 by ring, hZ4]
  have hlam_t2 : ∀ j, Y * Z * algebraMap F E (lam j) = t j * Z / (z2 * z1) := fun j ↦ by
    rw [hY_eq]; simp only [t]; field_simp
  have hlam_t6 : ∀ j, Y ^ q * Z * algebraMap F E (lam j) = t j * Z / (z3 * z2) := fun j ↦ by
    rw [hYq_eq]; simp only [t]; field_simp
  let c0 : E := -(Z - z1) * (Z - z2) / (z1 * z2)
  let c6 : E := -(Z - z2) * (Z - z3) / (z2 * z3)
  have hc0 : c0 ≠ 0 := div_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr fun h ↦
      absurd (horbZ (show orbZ 0 = orbZ 1 from h)) (by decide)))
      (sub_ne_zero.mpr fun h ↦
        absurd (horbZ (show orbZ 0 = orbZ 2 from h)) (by decide)))
    (mul_ne_zero hz1 hz2)
  refine rank_eq_six_of_frob_cauchy hdim hZ2 ht_inj ht0 htfrob hc0 (fun j ↦ ?_)
    (Or.inl ⟨c6, fun j ↦ ?_⟩)
  · simp only [frobSystemMatrix_castLE, frobSystemMatrix_col_eight, Matrix.cons_val, ← hq_def]
    rw [pow_add, pow_add, pow_one, hDq2 j, hDq j, hD j, pow_add, pow_one, hNq j, hN j, hlam_t2 j]
    have htZj := htZ j
    have htz3j := htz3 j
    dsimp only [c0]; field_simp; ring
  · simp only [frobSystemMatrix_castLE, frobSystemMatrix_col_eight, Matrix.cons_val, ← hq_def]
    rw [pow_add, hDq2 j, hDq j, hNq j, hlam_t6 j]
    have htZj := htZ j
    dsimp only [c6]; field_simp; ring

/-- Combined rank upper bound across all three solution branches of System `(3)`: over a
degree-four finite-field extension `E / F`, if `Y, Z` do not both lie in `frobeniusPow F E 1`,
`lam : Fin 8 → F` is injective with nonzero entries, and `(Y, Z)` satisfies one of `(R1)`, `(R2)`,
or `(R3)`, then `(frobSystemMatrix F Y Z lam).rank < 10`. -/
theorem thm_ranghi_rank_lt_ten {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hdim : Module.finrank F E = 4) {Y Z : E} {lam : Fin 8 → F}
    (hlam_inj : Function.Injective lam) (hlam_ne : ∀ j : Fin 8, lam j ≠ 0)
    (hnotboth : ¬ (Y ∈ IntermediateField.frobeniusPow F E 1 ∧
      Z ∈ IntermediateField.frobeniusPow F E 1))
    (hbranch :
      (Y ∈ IntermediateField.frobeniusPow F E 1 ∨
        Z ∈ IntermediateField.frobeniusPow F E 1) ∨
      (Y ∉ IntermediateField.frobeniusPow F E 2 ∧
        ∃ ρ : Fˣ, Z = algebraMap F E (ρ : F) * Y ^ (Fintype.card F + 1)) ∨
      (Z ∉ IntermediateField.frobeniusPow F E 2 ∧
        ∃ ρ : Fˣ, Y = algebraMap F E (ρ : F) / Z ^ (Fintype.card F ^ 2 + Fintype.card F))) :
    (frobSystemMatrix F Y Z lam).rank < 10 := by
  rcases hbranch with h1 | ⟨hY2, hZ⟩ | ⟨hZ2, hY⟩
  · rw [thm_ranghi_R1_of_not_both hdim hnotboth h1]
    decide
  · rw [thm_ranghi_R2 hdim hlam_inj hlam_ne hY2 hZ]
    decide
  · rw [thm_ranghi_R3 hdim hlam_inj hlam_ne hZ2 hY]
    decide

end ThmRanghi

end Papers.arxiv_2201_08242
