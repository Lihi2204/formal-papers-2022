module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malik Amir, Yang-Hui He, Kyu-Hwan Lee,
   Thomas Oliver, Eldar Sultanow, "Machine Learning Class Numbers of Real Quadratic Fields",
   arXiv:2209.09283v1 (v1), https://arxiv.org/abs/2209.09283, DOI:
   https://doi.org/10.1142/S2810939223500016. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09283.ErrataGhComp
public import Papers.arxiv_2209_09283.SymbolicClassifiers
public import Papers.arxiv_2209_09283.TableWitnesses

/-!
# Source statement discrepancies and compiling counterexamples

This module establishes compiling counterexamples on genuine real quadratic field carriers
(`QuadField d`, `classNumberQuad d`, `zetaCoeffQuad d`, `countingG`, `countingGInter`,
`sampleCollisions`, `symbolicScore12`, and `symbolicPredictor12`) for each of the six statement
discrepancies documented in `README.md#formalization-notes` for `arXiv:2209.09283v1`
(`MLCN.tex`, DOI `10.1142/S2810939223500016`), under standard Lean
axioms.

## Main declarations

* **Item 1 (`\label{tab:g123}`, `MLCN.tex` lines 439–450)**:
  `errata_table1_h1_0_0_2_d19`, `errata_table1_h1_0_0_2_d2_smallest`,
  `errata_table1_h3_2_2_2_d316`, `errata_table1_h3_2_2_2_d79_smallest`, and
  `errata_table1_radicand_vs_discriminant_order`.
* **Item 2 (`\label{exg12g13}`, `MLCN.tex` line 471)**:
  `errata_example_3_6_g13_ne_27` and `errata_example_3_6_g13_eq_16_of_gt_7273`.
* **Item 3 (`\eqref{anrangerefined}`, `\eqref{eq.ghcomp}`, `\label{e:=0}`, `MLCN.tex` lines 483,
  502, 552)**:
  `errata_anrangerefined_counterexample`, `errata_ghcomp_counterexample`, and
  `errata_example_3_9_cardFactors_740_940`.
* **Item 4 (`\eqref{eq.a9}`, `MLCN.tex` line 492)**:
  `errata_prime_sq_ramified_counterexample` and `errata_prime_sq_unramified_counterexample`.
* **Item 5 (`\label{tab:collision}`, `MLCN.tex` line 610)**:
  `errata_table3_2_4_7_collision`.
* **Item 6 (`\eqref{eq.F3t3}`, `MLCN.tex` lines 883–886)**:
  `errataSymbolicRadicand` (`2309 * 2333 = 5386897`) and
  `errata_symbolic_interval_counterexample`.

## Source correspondence

* `MLCN.tex` (`arXiv:2209.09283v1`), Section 3.1 (lines 439–450,
  471), Section 3.2 (lines 483, 492, 502), Section 3.3 (line 552), Section 3.4 (line 610), and
  Section 4.2 (lines 883–886).

## Formalization notes

* Provides the formal counterexample theorems cited in `README.md#formalization-notes`.
-/

public section

open NumberField
open scoped NumberField

namespace Papers.arxiv_2209_09283

/-! ### Item 1: Section 3.1, `\label{tab:g123}` (`MLCN.tex` lines 439–450) -/

/-- For `d = 19`, `ℚ(√19)` has square-free radicand `19 > 1` and class number `1`, with
`(a_3, a_5, a_7) = (2, 2, 0) ≠ (0, 0, 2)`. -/
theorem errata_table1_h1_0_0_2_d19 :
    1 < (19 : ℕ) ∧ Squarefree (19 : ℤ) ∧ classNumberQuad 19 = 1 ∧
      zetaTriple 19 3 5 7 = (2, 2, 0) ∧ zetaTriple 19 3 5 7 ≠ (0, 0, 2) := by
  have hw := table1_h1_witnesses (19, (2, 2, 0)) (by rw [table1H1Entries_def]; decide)
  have ht : zetaTriple 19 3 5 7 = (2, 2, 0) := by rw [zetaTriple_def]; exact hw.2.2
  exact ⟨by decide, hw.1, hw.2.1, ht, by rw [ht]; decide⟩

/-- For `d = 2`, `ℚ(√2)` has square-free radicand `2 > 1`, class number `1`, and
`(a_3, a_5, a_7) = (0, 0, 2)`, and `2` is the smallest integer `d > 1` with these properties. -/
theorem errata_table1_h1_0_0_2_d2_smallest :
    1 < (2 : ℕ) ∧ Squarefree (2 : ℤ) ∧ classNumberQuad 2 = 1 ∧
      zetaTriple 2 3 5 7 = (0, 0, 2) ∧
      ∀ d : ℕ, 1 < d → Squarefree (d : ℤ) → classNumberQuad d = 1 →
        zetaTriple d 3 5 7 = (0, 0, 2) → 2 ≤ d := by
  have hw := table1_h1_witnesses (2, (0, 0, 2)) (by rw [table1H1Entries_def]; decide)
  exact ⟨by decide, hw.1, hw.2.1, by rw [zetaTriple_def]; exact hw.2.2,
    fun d hd _ _ _ ↦ by omega⟩

/-- The integer `316 = 4 · 79 = quadDisc 79` is not square-free, whereas `d = 79 < 316` is
square-free and satisfies `classNumberQuad 79 = 3` and `(a_3, a_5, a_7) = (2, 2, 2)`. -/
theorem errata_table1_h3_2_2_2_d316 :
    ¬ Squarefree (316 : ℤ) ∧ quadDisc 79 = 316 ∧ 79 < 316 ∧
      1 < (79 : ℕ) ∧ Squarefree (79 : ℤ) ∧ classNumberQuad 79 = 3 ∧
      zetaTriple 79 3 5 7 = (2, 2, 2) := by
  have hnsf : ¬ Squarefree (316 : ℤ) := fun h ↦ by
    have hu : IsUnit (2 : ℤ) := h 2 ⟨79, by decide⟩
    rcases Int.isUnit_iff.mp hu with h1 | hm1 <;> omega
  have hw := table1_h3_witnesses (79, (2, 2, 2)) (by rw [table1H3Entries_def]; decide)
  refine ⟨hnsf, by rw [quadDisc_def]; decide, by decide, by decide, hw.1, hw.2.1, ?_⟩
  rw [zetaTriple_def]; exact hw.2.2

/-- Among square-free radicands `d > 1`, `d = 79` is the smallest with `classNumberQuad d = 3`
and `(a_3, a_5, a_7) = (2, 2, 2)` (the only square-free `1 < d < 79` realizing `(2, 2, 2)` is
`d = 46`, which has `classNumberQuad 46 = 1`). -/
theorem errata_table1_h3_2_2_2_d79_smallest :
    ∀ d : ℕ, 1 < d → d < 79 → Squarefree (d : ℤ) → zetaTriple d 3 5 7 = (2, 2, 2) →
      classNumberQuad d ≠ 3 := by
  intro d hd1 hd79 hsf hv
  have hsmall : (zetaCoeffQuadSmall d 3, zetaCoeffQuadSmall d 5, zetaCoeffQuadSmall d 7) =
      (2, 2, 2) := by
    rw [← zetaCoeffQuad_eq_zetaCoeffQuadSmall d (by decide) (by decide),
      ← zetaCoeffQuad_eq_zetaCoeffQuadSmall d (by decide) (by decide),
      ← zetaCoeffQuad_eq_zetaCoeffQuadSmall d (by decide) (by decide), ← zetaTriple_def, hv]
  have hd_cands : d ∈ ({4, 16, 46, 64} : Finset ℕ) := by
    have hmem : d ∈ (Finset.Ioo 1 79).filter (fun k : ℕ ↦
        (zetaCoeffQuadSmall k 3, zetaCoeffQuadSmall k 5, zetaCoeffQuadSmall k 7) = (2, 2, 2)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hd1, hd79⟩, hsmall⟩
    have heq : (Finset.Ioo 1 79).filter (fun k : ℕ ↦
        (zetaCoeffQuadSmall k 3, zetaCoeffQuadSmall k 5, zetaCoeffQuadSmall k 7) = (2, 2, 2)) =
        {4, 16, 46, 64} := by decide
    rwa [heq] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd_cands
  rcases hd_cands with rfl | rfl | rfl | rfl
  · exfalso; rcases Int.isUnit_iff.mp (hsf 2 ⟨1, by decide⟩) with h | h <;> omega
  · exfalso; rcases Int.isUnit_iff.mp (hsf 2 ⟨4, by decide⟩) with h | h <;> omega
  · rw [Nat.cast_ofNat, classNumberQuad_46]; decide
  · exfalso; rcases Int.isUnit_iff.mp (hsf 2 ⟨16, by decide⟩) with h | h <;> omega

/-- Comparison between smallest-discriminant radicands `(185, 473, 733)` and smaller square-free
radicands `(110, 443, 223)` realizing the cells `(2, (0, 1, 0))`, `(3, (0, 0, 2))`, and
`(3, (2, 0, 0))`. -/
theorem errata_table1_radicand_vs_discriminant_order :
    (110 < 185 ∧ quadDisc 185 < quadDisc 110 ∧
      Squarefree (110 : ℤ) ∧ classNumberQuad 110 = 2 ∧ zetaTriple 110 3 5 7 = (0, 1, 0) ∧
      Squarefree (185 : ℤ) ∧ classNumberQuad 185 = 2 ∧ zetaTriple 185 3 5 7 = (0, 1, 0)) ∧
    (443 < 473 ∧ quadDisc 473 < quadDisc 443 ∧
      Squarefree (443 : ℤ) ∧ classNumberQuad 443 = 3 ∧ zetaTriple 443 3 5 7 = (0, 0, 2) ∧
      Squarefree (473 : ℤ) ∧ classNumberQuad 473 = 3 ∧ zetaTriple 473 3 5 7 = (0, 0, 2)) ∧
    (223 < 733 ∧ quadDisc 733 < quadDisc 223 ∧
      Squarefree (223 : ℤ) ∧ classNumberQuad 223 = 3 ∧ zetaTriple 223 3 5 7 = (2, 0, 0) ∧
      Squarefree (733 : ℤ) ∧ classNumberQuad 733 = 3 ∧ zetaTriple 733 3 5 7 = (2, 0, 0)) := by
  have hw185 := table1_h2_witnesses (185, (0, 1, 0)) (by rw [table1H2Entries_def]; decide)
  have hw473 := table1_h3_witnesses (473, (0, 0, 2)) (by rw [table1H3Entries_def]; decide)
  have hw733 := table1_h3_witnesses (733, (2, 0, 0)) (by rw [table1H3Entries_def]; decide)
  have hw110 := table1_h2_cell_110
  have hw443 := table1_h3_cell_443
  have hw223 := table1_h3_cell_223
  refine ⟨⟨by decide, by rw [quadDisc_def, quadDisc_def]; decide,
      hw110.1, hw110.2.1, by rw [zetaTriple_def]; exact hw110.2.2,
      hw185.1, hw185.2.1, by rw [zetaTriple_def]; exact hw185.2.2⟩,
    ⟨by decide, by rw [quadDisc_def, quadDisc_def]; decide,
      hw443.1, hw443.2.1, by rw [zetaTriple_def]; exact hw443.2.2,
      hw473.1, hw473.2.1, by rw [zetaTriple_def]; exact hw473.2.2⟩,
    ⟨by decide, by rw [quadDisc_def, quadDisc_def]; decide,
      hw223.1, hw223.2.1, by rw [zetaTriple_def]; exact hw223.2.2,
      hw733.1, hw733.2.1, by rw [zetaTriple_def]; exact hw733.2.2⟩⟩

/-! ### Item 2: Section 3.1, `\label{exg12g13}` (`MLCN.tex` line 471) -/

private def class3AllowedTriples : Finset (ℤ × ℤ × ℤ) :=
  (({0, 1, 2} : Finset ℤ) ×ˢ ({0, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ)) \
    ({(1, 0, 1), (1, 2, 1)} : Finset (ℤ × ℤ × ℤ))

private lemma card_class3AllowedTriples : class3AllowedTriples.card = 16 := by decide

private lemma zetaCoeffQuad_five_ne_one_of_classNumberQuad_eq_three {d : ℕ} (hd1 : 1 < d)
    (hsf : Squarefree (d : ℤ)) (hh : classNumberQuad d = 3) : zetaCoeffQuad d 5 ≠ 1 := by
  intro ha5
  have hdvd5 : (5 : ℤ) ∣ quadDisc d :=
    (zetaCoeffQuad_prime_eq_one_iff_dvd d (by decide)).mp ha5
  have hodd : Odd (classNumberQuad d) := hh ▸ ⟨1, rfl⟩
  rcases (odd_classNumberQuad_iff_radicand hsf (by omega)).mp hodd with
      hd2 | ⟨p, hp, _, hdp⟩ | ⟨p, hp, hp3, hd2p⟩ | ⟨p₁, p₂, hp₁, hp₂, _, hp₁3, hp₂3, hdp12⟩
  · have : d = 2 := by omega
    subst this; rw [quadDisc_def] at hdvd5; omega
  · have hdeq : d = p := by omega
    subst hdeq
    have h5dvd_nat : 5 ∣ 4 * d := by
      rw [quadDisc_def] at hdvd5
      split_ifs at hdvd5
      · exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp hdvd5) 4
      · exact Int.natCast_dvd_natCast.mp (by simpa using hdvd5)
    have h5d : 5 ∣ d := (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 5 4) h5dvd_nat)
    have hd5 : d = 5 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h5d).symm
    subst hd5; rw [Nat.cast_ofNat, classNumberQuad_5] at hh; omega
  · have hdeq : d = 2 * p := by omega
    subst hdeq
    have h5dvd_nat : 5 ∣ 8 * p := by
      rw [quadDisc_def] at hdvd5; split_ifs at hdvd5 <;> omega
    have h5p : 5 ∣ p := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 5 8) h5dvd_nat
    have hp5 : p = 5 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h5p).symm
    omega
  · have hdeq : d = p₁ * p₂ := by exact_mod_cast hdp12
    subst hdeq
    have hd_mod1 : ((p₁ * p₂ : ℕ) : ℤ) % 4 = 1 := by
      have hm := Nat.mul_mod p₁ p₂ 4; rw [hp₁3, hp₂3] at hm; exact_mod_cast hm
    rw [quadDisc_of_mod_four_eq_one hd_mod1] at hdvd5
    have h5mul : 5 ∣ p₁ * p₂ := Int.natCast_dvd_natCast.mp hdvd5
    rcases (by decide : Nat.Prime 5).dvd_mul.mp h5mul with h51 | h52
    · have := ((Nat.prime_dvd_prime_iff_eq (by decide) hp₁).mp h51).symm; omega
    · have := ((Nat.prime_dvd_prime_iff_eq (by decide) hp₂).mp h52).symm; omega

private lemma not_zetaCoeffQuad_three_and_seven_eq_one_of_classNumberQuad_eq_three {d : ℕ}
    (hd1 : 1 < d) (hsf : Squarefree (d : ℤ)) (hh : classNumberQuad d = 3) :
    ¬ (zetaCoeffQuad d 3 = 1 ∧ zetaCoeffQuad d 7 = 1) := by
  rintro ⟨ha3, ha7⟩
  have hdvd3 : (3 : ℤ) ∣ quadDisc d :=
    (zetaCoeffQuad_prime_eq_one_iff_dvd d (by decide)).mp ha3
  have hdvd7 : (7 : ℤ) ∣ quadDisc d :=
    (zetaCoeffQuad_prime_eq_one_iff_dvd d (by decide)).mp ha7
  have hodd : Odd (classNumberQuad d) := hh ▸ ⟨1, rfl⟩
  rcases (odd_classNumberQuad_iff_radicand hsf (by omega)).mp hodd with
      hd2 | ⟨p, hp, _, hdp⟩ | ⟨p, hp, _, hd2p⟩ | ⟨p₁, p₂, hp₁, hp₂, _, hp₁3, hp₂3, hdp12⟩
  · have : d = 2 := by omega
    subst this; rw [quadDisc_def] at hdvd3; omega
  · have hdeq : d = p := by omega
    subst hdeq
    have h3p : 3 ∣ d := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 4)
      (by rw [quadDisc_def] at hdvd3; split_ifs at hdvd3
          · exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp hdvd3) 4
          · exact Int.natCast_dvd_natCast.mp (by simpa using hdvd3))
    have h7p : 7 ∣ d := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 7 4)
      (by rw [quadDisc_def] at hdvd7; split_ifs at hdvd7
          · exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp hdvd7) 4
          · exact Int.natCast_dvd_natCast.mp (by simpa using hdvd7))
    have hd3 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h3p).symm
    have hd7 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h7p).symm
    omega
  · have hdeq : d = 2 * p := by omega
    subst hdeq
    have h3p : 3 ∣ p := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 8)
      (by rw [quadDisc_def] at hdvd3; split_ifs at hdvd3 <;> omega)
    have h7p : 7 ∣ p := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 7 8)
      (by rw [quadDisc_def] at hdvd7; split_ifs at hdvd7 <;> omega)
    have hp3' := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h3p).symm
    have hp7' := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h7p).symm
    omega
  · have hdeq : d = p₁ * p₂ := by exact_mod_cast hdp12
    subst hdeq
    have hd_mod1 : ((p₁ * p₂ : ℕ) : ℤ) % 4 = 1 := by
      have hm := Nat.mul_mod p₁ p₂ 4; rw [hp₁3, hp₂3] at hm; exact_mod_cast hm
    rw [quadDisc_of_mod_four_eq_one hd_mod1] at hdvd3 hdvd7
    have h3mul : 3 ∣ p₁ * p₂ := Int.natCast_dvd_natCast.mp hdvd3
    have h7mul : 7 ∣ p₁ * p₂ := Int.natCast_dvd_natCast.mp hdvd7
    have hd21 : p₁ * p₂ = 21 := by
      rcases (by decide : Nat.Prime 3).dvd_mul.mp h3mul with h31 | h32 <;>
        rcases (by decide : Nat.Prime 7).dvd_mul.mp h7mul with h71 | h72
      · have := ((Nat.prime_dvd_prime_iff_eq (by decide) hp₁).mp h31).symm
        have := ((Nat.prime_dvd_prime_iff_eq (by decide) hp₁).mp h71).symm; omega
      · have e1 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp₁).mp h31).symm
        have e2 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp₂).mp h72).symm; subst e1 e2; rfl
      · have e1 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp₂).mp h32).symm
        have e2 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp₁).mp h71).symm; subst e1 e2; rfl
      · have := ((Nat.prime_dvd_prime_iff_eq (by decide) hp₂).mp h32).symm
        have := ((Nat.prime_dvd_prime_iff_eq (by decide) hp₂).mp h72).symm; omega
    rw [hd21, Nat.cast_ofNat, classNumberQuad_21] at hh; omega

private lemma realizedTriples_class3_subset (X : ℝ) :
    realizedTriples X 3 3 5 7 ⊆ class3AllowedTriples := by
  intro v hv
  rw [mem_realizedTriples_iff, countingF_pos_iff] at hv
  obtain ⟨d, hd1, hsf, _, hh, rfl⟩ := hv
  have h3 := zetaCoeffQuad_prime_mem d (by decide : Nat.Prime 3)
  have h5 := zetaCoeffQuad_prime_mem d (by decide : Nat.Prime 5)
  have h7 := zetaCoeffQuad_prime_mem d (by decide : Nat.Prime 7)
  have h5_ne1 := zetaCoeffQuad_five_ne_one_of_classNumberQuad_eq_three hd1 hsf hh
  have h37_not := not_zetaCoeffQuad_three_and_seven_eq_one_of_classNumberQuad_eq_three hd1 hsf hh
  have h5_mem : zetaCoeffQuad d 5 ∈ ({0, 2} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5 ⊢
    rcases h5 with h | h | h
    exacts [Or.inl h, absurd h h5_ne1, Or.inr h]
  rw [class3AllowedTriples, Finset.mem_sdiff, zetaTriple_def]
  refine ⟨Finset.mk_mem_product h3 (Finset.mk_mem_product h5_mem h7), ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rintro (⟨h31, _, h71⟩ | ⟨h31, _, h71⟩) <;> exact h37_not ⟨h31, h71⟩

/-- For every cutoff `X : ℝ`, `g_{1,3}(3, 5, 7) ≤ 16` and hence `g_{1,3}(3, 5, 7) ≠ 27`. -/
theorem errata_example_3_6_g13_ne_27 (X : ℝ) :
    countingGInter X 1 3 3 5 7 ≤ 16 ∧ countingGInter X 1 3 3 5 7 ≠ 27 := by
  have hle3 : countingG X 3 3 5 7 ≤ 16 := by
    rw [countingG_def, ← card_class3AllowedTriples]
    exact Finset.card_le_card (realizedTriples_class3_subset X)
  have hle : countingGInter X 1 3 3 5 7 ≤ 16 :=
    ((countingGInter_le_min X 1 3 3 5 7).trans (min_le_right _ _)).trans hle3
  exact ⟨hle, by omega⟩

/-- For every cutoff `X > 7273`, `g_{1,3}(3, 5, 7) = 16`. -/
theorem errata_example_3_6_g13_eq_16_of_gt_7273 {X : ℝ} (hX : 7273 < X) :
    countingGInter X 1 3 3 5 7 = 16 := by
  have hsub : class3AllowedTriples ⊆ commonRealizedTriples X 1 3 3 5 7 := by
    intro v hv
    have hv1 : ∃ e ∈ table1H1Entries, e.2 = v ∧ 1 < e.1 ∧ e.1 ≤ 7273 := by
      rw [table1H1Entries_def]; revert v hv; decide
    have hv3 : ∃ e ∈ table1H3Entries, e.2 = v ∧ 1 < e.1 ∧ e.1 ≤ 7273 := by
      clear hv1; rw [table1H3Entries_def]; revert v hv; decide
    obtain ⟨⟨d₁, v₁⟩, hm₁, rfl, hd₁_gt, hd₁_le⟩ := hv1
    obtain ⟨⟨d₃, v₃⟩, hm₃, heq₃, hd₃_gt, hd₃_le⟩ := hv3
    have hw₁ := table1_h1_witnesses (d₁, v₁) hm₁
    have hw₃ := table1_h3_witnesses (d₃, v₃) hm₃
    have hd₁_lt : (d₁ : ℝ) < X := lt_of_le_of_lt (by exact_mod_cast hd₁_le) hX
    have hd₃_lt : (d₃ : ℝ) < X := lt_of_le_of_lt (by exact_mod_cast hd₃_le) hX
    rw [mem_commonRealizedTriples_iff, countingF_pos_iff, countingF_pos_iff]
    exact ⟨⟨d₁, hd₁_gt, hw₁.1, hd₁_lt, hw₁.2.1, by rw [zetaTriple_def]; exact hw₁.2.2⟩,
      ⟨d₃, hd₃_gt, hw₃.1, hd₃_lt, hw₃.2.1, by rw [zetaTriple_def, ← heq₃]; exact hw₃.2.2⟩⟩
  have hsup : commonRealizedTriples X 1 3 3 5 7 ⊆ class3AllowedTriples := by
    rw [commonRealizedTriples_def]
    exact Finset.inter_subset_right.trans (realizedTriples_class3_subset X)
  rw [countingGInter_def, Finset.Subset.antisymm hsup hsub, card_class3AllowedTriples]

/-! ### Item 3: Section 3.2 & Section 3.3 (`\eqref{anrangerefined}`, `\eqref{eq.ghcomp}`,
`\label{e:=0}`) -/

/-- Counterexample to `a_n ∈ {0, 1, …, Ω(n) + 1}` on `ℚ(√73)` at `n = 6`:
`73` is square-free with `classNumberQuad 73 = 1`, `Ω(6) = 2`, and `a_6 = 4 > 3 = Ω(6) + 1`. -/
theorem errata_anrangerefined_counterexample :
    1 < (73 : ℤ) ∧ Squarefree (73 : ℤ) ∧ classNumberQuad 73 = 1 ∧
      ArithmeticFunction.cardFactors 6 = 2 ∧ zetaCoeffQuad 73 6 = 4 ∧
      (ArithmeticFunction.cardFactors 6 : ℤ) + 1 < zetaCoeffQuad 73 6 := by
  have hΩ : ArithmeticFunction.cardFactors 6 = 2 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_three]
  exact ⟨by decide, squarefree_73, classNumberQuad_73, hΩ, zetaCoeffQuad_73_6,
    zetaCoeffQuad_73_6_gt_cardFactors_add_one⟩

/-- Counterexample to `g_h(l, m, n) ≤ (Ω(l) + 2)(Ω(m) + 2)(Ω(n) + 2)` at `h = 4` and
`(l, m, n) = (60, 7, 11)`: for every cutoff `X > 10545` (in particular `X = 10546`),
`55 ≤ g_4(60, 7, 11)` whereas `(Ω(60) + 2)(Ω(7) + 2)(Ω(11) + 2) = 54`. -/
theorem errata_ghcomp_counterexample {X : ℝ} (hX : 10545 < X) :
    55 ≤ countingG X 4 60 7 11 ∧
      (ArithmeticFunction.cardFactors 60 + 2) * (ArithmeticFunction.cardFactors 7 + 2) *
        (ArithmeticFunction.cardFactors 11 + 2) = 54 ∧
      ¬ (countingG X 4 60 7 11 ≤
        (ArithmeticFunction.cardFactors 60 + 2) * (ArithmeticFunction.cardFactors 7 + 2) *
          (ArithmeticFunction.cardFactors 11 + 2)) := by
  have hsub : (ghCompEntries.map Prod.snd).toFinset ⊆ realizedTriples X 4 60 7 11 := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    obtain ⟨hd1, hd_le, hsf, hh, htr⟩ := ghComp_witnesses e he
    have hd_lt : (e.1 : ℝ) < X := lt_of_le_of_lt (by exact_mod_cast hd_le) hX
    rw [mem_realizedTriples_iff, countingF_pos_iff]
    exact ⟨e.1, hd1, hsf, hd_lt, hh, htr⟩
  have hcard : ((ghCompEntries.map Prod.snd).toFinset).card = 55 := by
    rw [List.toFinset_card_of_nodup ghCompEntries_snd_nodup, List.length_map,
      ghCompEntries_length]
  have h55 : 55 ≤ countingG X 4 60 7 11 := by
    rw [countingG_def, ← hcard]
    exact Finset.card_le_card hsub
  have hΩ60 : ArithmeticFunction.cardFactors 60 = 4 := by
    rw [show (60 : ℕ) = 2 ^ 2 * (3 * 5) from rfl,
      ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two,
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_three,
      ArithmeticFunction.cardFactors_apply_prime (by decide)]
  have hΩ7 : ArithmeticFunction.cardFactors 7 = 1 :=
    ArithmeticFunction.cardFactors_apply_prime (by decide)
  have hΩ11 : ArithmeticFunction.cardFactors 11 = 1 :=
    ArithmeticFunction.cardFactors_apply_prime (by decide)
  have hprod : (ArithmeticFunction.cardFactors 60 + 2) * (ArithmeticFunction.cardFactors 7 + 2) *
      (ArithmeticFunction.cardFactors 11 + 2) = 54 := by
    rw [hΩ60, hΩ7, hΩ11]
  exact ⟨h55, hprod, by omega⟩

/-- Prime-factor-with-multiplicity counts `Ω(740) = 4` and `Ω(940) = 4`, contrasted with the
distinct-prime-factor counts `ω(740) = 3` and `ω(940) = 3`. -/
theorem errata_example_3_9_cardFactors_740_940 :
    ArithmeticFunction.cardFactors 740 = 4 ∧ ArithmeticFunction.cardFactors 940 = 4 ∧
      ArithmeticFunction.cardFactors 740 ≠ 3 ∧ ArithmeticFunction.cardFactors 940 ≠ 3 ∧
      (740 : ℕ).primeFactors.card = 3 ∧ (940 : ℕ).primeFactors.card = 3 := by
  have hc := cardFactors_example_triples
  have hpf740 : (740 : ℕ).primeFactors = {2, 5, 37} := by
    rw [show (740 : ℕ) = 2 ^ 2 * (5 * 37) from rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
      (isPrimeBool_eq_true (p := 5) (by decide)).primeFactors,
      (isPrimeBool_eq_true (p := 37) (by decide)).primeFactors]
    rfl
  have hpf940 : (940 : ℕ).primeFactors = {2, 5, 47} := by
    rw [show (940 : ℕ) = 2 ^ 2 * (5 * 47) from rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
      (isPrimeBool_eq_true (p := 5) (by decide)).primeFactors,
      (isPrimeBool_eq_true (p := 47) (by decide)).primeFactors]
    rfl
  refine ⟨hc.2.1, hc.2.2.1, by omega, by omega, ?_, ?_⟩
  · rw [hpf740]; decide
  · rw [hpf940]; decide

/-! ### Item 4: Section 3.2, prime-square criterion after `\eqref{eq.a9}` (`MLCN.tex` line 492) -/

/-- Scoped `Fact (¬ IsSquare (10 : ℤ))` instance for `QuadField 10`. -/
scoped instance instFactNotIsSquare10 : Fact (¬ IsSquare (10 : ℤ)) :=
  ⟨not_isSquare_of_squarefree_gt_one squarefree_10 (by decide)⟩

/-- Scoped `Fact (¬ IsSquare (33 : ℤ))` instance for `QuadField 33`. -/
scoped instance instFactNotIsSquare33 : Fact (¬ IsSquare (33 : ℤ)) :=
  ⟨not_isSquare_of_squarefree_gt_one squarefree_33 (by decide)⟩

/-- In `ℚ(√10)`, the prime `2` is ramified, yet `a_{2^2} = 1 ≠ 3`. -/
theorem errata_prime_sq_ramified_counterexample :
    1 < (10 : ℤ) ∧ Squarefree (10 : ℤ) ∧ classNumberQuad 10 = 2 ∧ Nat.Prime 2 ∧
      2 ∈ NumberField.ramifiedPrimes (QuadField 10) ∧
      zetaCoeffQuad 10 (2 ^ 2) = 1 ∧ zetaCoeffQuad 10 (2 ^ 2) ≠ 3 := by
  have ha2 : zetaCoeffQuad 10 2 = 1 := by
    rw [zetaCoeffQuad_eq_zetaCoeffQuadSmall 10 (by decide) (by decide)]; decide
  have hram : 2 ∈ NumberField.ramifiedPrimes (QuadField 10) :=
    (zetaCoeffQuad_prime_eq_one_iff_mem_ramifiedPrimes squarefree_10 Nat.prime_two).mp ha2
  have ha4 : zetaCoeffQuad 10 (2 ^ 2) = 1 := by
    rw [show 2 ^ 2 = 4 from rfl,
      zetaCoeffQuad_eq_zetaCoeffQuadSmall 10 (by decide) (by decide)]; decide
  exact ⟨by decide, squarefree_10, classNumberQuad_10, Nat.prime_two, hram, ha4, by omega⟩

/-- In `ℚ(√33)`, the prime `2` is unramified (in fact split), yet `a_{2^2} = 3 ≠ 1`. -/
theorem errata_prime_sq_unramified_counterexample :
    1 < (33 : ℤ) ∧ Squarefree (33 : ℤ) ∧ classNumberQuad 33 = 1 ∧ Nat.Prime 2 ∧
      2 ∉ NumberField.ramifiedPrimes (QuadField 33) ∧
      zetaCoeffQuad 33 (2 ^ 2) = 3 ∧ zetaCoeffQuad 33 (2 ^ 2) ≠ 1 := by
  have ha2 : zetaCoeffQuad 33 2 = 2 := by
    rw [zetaCoeffQuad_eq_zetaCoeffQuadSmall 33 (by decide) (by decide)]; decide
  have hunram : 2 ∉ NumberField.ramifiedPrimes (QuadField 33) := fun hram ↦ by
    have h1 :=
      (zetaCoeffQuad_prime_eq_one_iff_mem_ramifiedPrimes squarefree_33 Nat.prime_two).mpr hram
    omega
  have ha4 : zetaCoeffQuad 33 (2 ^ 2) = 3 := by
    rw [show 2 ^ 2 = 4 from rfl,
      zetaCoeffQuad_eq_zetaCoeffQuadSmall 33 (by decide) (by decide)]; decide
  exact ⟨by decide, squarefree_33, classNumberQuad_33, Nat.prime_two, hunram, ha4, by omega⟩

/-! ### Item 5: Section 3.4, `\label{tab:collision}` (`MLCN.tex` line 610) -/

/-- In the seven-row sample `table3SampleRadicands`, the distinct class-number-`1` radicands `5`
and `61` both realize `(a_2, a_4, a_7) = (0, 1, 0)`, yielding `2` collisions at `(0, 1, 0)`. -/
theorem errata_table3_2_4_7_collision :
    5 ∈ table3SampleRadicands ∧ 61 ∈ table3SampleRadicands ∧ (5 : ℕ) ≠ 61 ∧
      Squarefree (5 : ℤ) ∧ Squarefree (61 : ℤ) ∧
      classNumberQuad 5 = 1 ∧ classNumberQuad 61 = 1 ∧
      zetaTriple 5 2 4 7 = (0, 1, 0) ∧ zetaTriple 61 2 4 7 = (0, 1, 0) ∧
      sampleCollisions table3SampleRadicands 2 4 7 (0, 1, 0) = 2 ∧
      ¬ (∀ v : ℤ × ℤ × ℤ, sampleCollisions table3SampleRadicands 2 4 7 v ≤ 1) := by
  have h5 : zetaTriple 5 2 4 7 = (0, 1, 0) := by
    rw [zetaTriple_def, zetaCoeffQuad_eq_zetaCoeffQuadSmall 5 (by decide) (by decide),
      zetaCoeffQuad_eq_zetaCoeffQuadSmall 5 (by decide) (by decide),
      zetaCoeffQuad_eq_zetaCoeffQuadSmall 5 (by decide) (by decide)]; decide
  have h61 : zetaTriple 61 2 4 7 = (0, 1, 0) := by
    rw [zetaTriple_def, zetaCoeffQuad_eq_zetaCoeffQuadSmall 61 (by decide) (by decide),
      zetaCoeffQuad_eq_zetaCoeffQuadSmall 61 (by decide) (by decide),
      zetaCoeffQuad_eq_zetaCoeffQuadSmall 61 (by decide) (by decide)]; decide
  have hcol := sampleCollisions_table3_2_4_7_zero_one_zero
  refine ⟨by rw [table3SampleRadicands_def]; decide, by rw [table3SampleRadicands_def]; decide,
    by decide, squarefree_5, squarefree_61, classNumberQuad_5, classNumberQuad_61, h5, h61, hcol,
    fun hall ↦ ?_⟩
  have hle := hall (0, 1, 0); omega

/-! ### Item 6: Section 4.2, `\eqref{eq.F3t3}` (`MLCN.tex` lines 883–886) -/

/-- Explicit square-free real quadratic radicand `d = 2309 · 2333 = 5386897` with two ramified
primes `2309 < 2333`, both congruent to `1` modulo `4`. -/
def errataSymbolicRadicand : ℤ := 2309 * 2333

/-- Unfolding equation for `errataSymbolicRadicand`. -/
theorem errataSymbolicRadicand_def : errataSymbolicRadicand = 2309 * 2333 := by rfl

private lemma prime_2333 : Nat.Prime 2333 :=
  isPrimeBool_eq_true (p := 2333) (by decide)

private lemma squarefree_errataSymbolicRadicand : Squarefree errataSymbolicRadicand := by
  rw [errataSymbolicRadicand_def, show (2309 * 2333 : ℤ) = ((5386897 : ℕ) : ℤ) by decide]
  exact squarefree_intCast_of_checkSquarefreeNat (ps := [2309, 2333]) (by decide)

private lemma primeFactors_quadDisc_errataSymbolicRadicand :
    (quadDisc errataSymbolicRadicand).natAbs.primeFactors = {2309, 2333} := by
  have hqd : (quadDisc errataSymbolicRadicand).natAbs = 2309 * 2333 := by
    rw [errataSymbolicRadicand_def, quadDisc_def]; decide
  rw [hqd, Nat.primeFactors_mul (by decide) (by decide), prime_2309.primeFactors,
    prime_2333.primeFactors]
  rfl

/-- Counterexample to the unrestricted periodic-interval characterization for `h_d^{(1,2)} < t`
when `n_d = 2`: on `d = 2309 · 2333`, `n_d = 2`, `p_1 = 2309 ≡ 1 (mod 4)`, `2 ∣ h_d` (`h_d ≠ 1`),
and `p_1` lies outside every interval `(4n - 2.2724, 4n + 0.27174)` (`n > 0`), yet accumulated
phase drift from `1.5703 < π / 2` yields `symbolicScore12 d < symbolicThreshold12` and
`symbolicPredictor12 d = 1`. -/
theorem errata_symbolic_interval_counterexample :
    1 < errataSymbolicRadicand ∧
      Squarefree errataSymbolicRadicand ∧
      ramifiedPrimeCount errataSymbolicRadicand = 2 ∧
      smallestRamifiedPrime errataSymbolicRadicand = 2309 ∧
      smallestRamifiedPrime errataSymbolicRadicand % 4 = 1 ∧
      2 ∣ classNumberQuad errataSymbolicRadicand ∧
      classNumberQuad errataSymbolicRadicand ≠ 1 ∧
      symbolicScore12 errataSymbolicRadicand < symbolicThreshold12 ∧
      symbolicPredictor12 errataSymbolicRadicand = 1 ∧
      ¬ (∃ n : ℕ, 0 < n ∧
          4 * (n : ℝ) - 2.2724 < (smallestRamifiedPrime errataSymbolicRadicand : ℝ) ∧
          (smallestRamifiedPrime errataSymbolicRadicand : ℝ) < 4 * (n : ℝ) + 0.27174) := by
  set d := errataSymbolicRadicand with hd_def
  have hd_eq : d = 2309 * 2333 := hd_def.trans errataSymbolicRadicand_def
  have hd1 : 1 < d := by rw [hd_eq]; decide
  have hsf : Squarefree d := squarefree_errataSymbolicRadicand
  have hpf := primeFactors_quadDisc_errataSymbolicRadicand
  have hr2 : ramifiedPrimeCount d = 2 := by
    rw [ramifiedPrimeCount_def, hpf, Finset.card_pair (by decide)]
  have hp1_mem : smallestRamifiedPrime d ∈ ({2309, 2333} : Finset ℕ) := by
    rw [← hpf]; exact smallestRamifiedPrime_mem_primeFactors hd1
  have hp1_le : smallestRamifiedPrime d ≤ 2309 :=
    smallestRamifiedPrime_le hd1 prime_2309 (by
      rw [hd_eq, quadDisc_of_mod_four_eq_one (by decide)]
      exact ⟨2333, rfl⟩)
  have hp1_eq : smallestRamifiedPrime d = 2309 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_mem
    rcases hp1_mem with h | h <;> omega
  have hndvd : ¬ (2333 : ℤ) ∣ 2309 := by decide
  have hge2 : 2 ≤ classNumberQuad d := by
    rw [hd_eq]
    exact two_le_classNumberQuad_mul_prime prime_2333 (by decide)
      (Int.squarefree_natCast.mpr prime_2309.squarefree) (by decide) hndvd
  have hnot_odd : ¬ Odd (classNumberQuad d) := by
    rw [odd_classNumberQuad_iff_radicand hsf hd1]
    rintro (h2 | ⟨p, hp, _, hdp⟩ | ⟨p, hp, _, hd2p⟩ | ⟨p₁, p₂, hp₁, hp₂, _, hp₁3, hp₂3, hdp12⟩)
    · rw [hd_eq] at h2; omega
    · have hpeq : p = 2309 * 2333 := by rw [hd_eq] at hdp; omega
      have := (Nat.dvd_prime hp).mp ⟨2333, hpeq⟩; omega
    · rw [hd_eq] at hd2p; omega
    · have hmul_eq : p₁ * p₂ = 2309 * 2333 := by
        have : ((p₁ * p₂ : ℕ) : ℤ) = ((2309 * 2333 : ℕ) : ℤ) := by
          push_cast; rw [← hdp12, hd_eq]; decide
        exact_mod_cast this
      rcases prime_2309.dvd_mul.mp ⟨2333, hmul_eq⟩ with h1 | h2
      · have := ((Nat.prime_dvd_prime_iff_eq prime_2309 hp₁).mp h1).symm; omega
      · have := ((Nat.prime_dvd_prime_iff_eq prime_2309 hp₂).mp h2).symm; omega
  have hdvd2 : 2 ∣ classNumberQuad d := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hnot_odd) |>
    fun hm ↦ ⟨classNumberQuad d / 2, by omega⟩
  have hscore : symbolicScore12 d < symbolicThreshold12 := by
    rw [symbolicScore12_def, hr2, hp1_eq]
    simpa using symbolicScore12_two_lt_threshold_at_2309
  have hpred : symbolicPredictor12 d = 1 := by
    rw [symbolicPredictor12_def]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hscore h
  have hno_int : ¬ (∃ n : ℕ, 0 < n ∧ 4 * (n : ℝ) - 2.2724 < (smallestRamifiedPrime d : ℝ) ∧
      (smallestRamifiedPrime d : ℝ) < 4 * (n : ℝ) + 0.27174) := by
    rw [hp1_eq, exists_pos_four_mul_interval_iff_mod_four_eq_three_or_eq_two prime_2309]
    decide
  exact ⟨hd1, hsf, hr2, hp1_eq, by rw [hp1_eq], hdvd2, by omega, hscore, hpred, hno_int⟩

end Papers.arxiv_2209_09283
