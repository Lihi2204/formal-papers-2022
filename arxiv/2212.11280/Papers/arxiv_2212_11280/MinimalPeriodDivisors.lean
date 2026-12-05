module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Subharmonic solutions for a class of predator-prey models
   with degenerate weights in periodic environments", arXiv:2212.11280 (v1),
   https://arxiv.org/abs/2212.11280. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2212_11280.BifurcationPolynomials
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits

/-! # Minimal-Period Polynomial Divisors and Proposition 2.2

Counterexample to `\label{pr2.2}` (`arXiv:2212.11280v1`, `LG-MH-Z4.tex`), sharp repair via
proper divisors and gcd-root closedness, and instantiations on `pBifPoly` and `qBifPoly`. -/

public section
namespace Papers.arxiv_2212_11280
open Polynomial Real Set

private def ceBlock (d : ℕ) : Finset ℕ :=
  if d = 4 then {0, 17}
  else if d = 6 then {0, 37}
  else if d = 12 then {145, 146, 147, 148, 149}
  else (Finset.range (Nat.totient d)).image fun k ↦ d ^ 2 + k + 1

private def ceDivs (n : ℕ) : Finset ℕ := n.divisors.filter (2 ≤ ·)

private def ceUnion (n : ℕ) : Finset ℕ := (ceDivs n).biUnion ceBlock

private noncomputable def cePoly (n : ℕ) : ℝ[X] :=
  ∏ m ∈ ceUnion n, (X - C (m : ℝ))

private lemma ceBlock_pos_bounds {d m : ℕ} (hd : 2 ≤ d) (hm : m ∈ ceBlock d) (hm0 : m ≠ 0) :
    d ^ 2 + 1 ≤ m ∧ m ≤ d ^ 2 + d := by
  unfold ceBlock at hm
  split_ifs at hm with h4 h6 h12
  · subst h4; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> omega
  · subst h6; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> omega
  · subst h12; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
    have hklt : k < d := lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.totient_le d)
    omega

private lemma ceBlock_eq_of_mem_nz {d₁ d₂ m : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (h₁ : m ∈ ceBlock d₁) (h₂ : m ∈ ceBlock d₂) (hm0 : m ≠ 0) : d₁ = d₂ := by
  have b₁ := ceBlock_pos_bounds hd₁ h₁ hm0
  have b₂ := ceBlock_pos_bounds hd₂ h₂ hm0
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith

private lemma ceBlock_witness {d : ℕ} (hd : 2 ≤ d) : d ^ 2 + 1 ∈ ceBlock d := by
  unfold ceBlock; split_ifs with h4 h6 h12
  · subst h4; decide
  · subst h6; decide
  · subst h12; decide
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.totient_pos.mpr (by omega)), by ring⟩

private lemma zero_mem_ceBlock_iff {d : ℕ} : 0 ∈ ceBlock d ↔ d = 4 ∨ d = 6 := by
  unfold ceBlock; split_ifs with h4 h6 h12
  · simp [h4]
  · simp [h6]
  · simp [h12]
  · simp [h4, h6]

private lemma ceBlock_card {d : ℕ} (hd : 2 ≤ d) (hd12 : d ≠ 12) :
    (ceBlock d).card = Nat.totient d := by
  unfold ceBlock; split_ifs with h4 h6
  · subst h4; decide
  · subst h6; decide
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]

private lemma divisors_eq_insert_one {n : ℕ} (hn : 2 ≤ n) :
    n.divisors = insert 1 (ceDivs n) := by
  ext d; simp only [ceDivs, Finset.mem_insert, Finset.mem_filter, Nat.mem_divisors]
  refine ⟨fun ⟨hdn, hn0⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hd0 : d ≠ 0 := fun h0 ↦ by simp [h0] at hdn; omega
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd0)) with h1d | h2d
    · exact Or.inl h1d.symm
    · exact Or.inr ⟨⟨hdn, hn0⟩, by omega⟩
  · rcases h with rfl | ⟨hd, _⟩
    exacts [⟨one_dvd n, by omega⟩, hd]

private lemma sum_ceDivs_totient {n : ℕ} (hn : 2 ≤ n) :
    ∑ d ∈ ceDivs n, Nat.totient d = n - 1 := by
  have hnot : 1 ∉ ceDivs n := by simp [ceDivs]
  have htot := Nat.sum_totient n
  rw [divisors_eq_insert_one hn, Finset.sum_insert hnot, Nat.totient_one] at htot
  omega

private lemma ceUnion_card {n : ℕ} (hn : 2 ≤ n) : (ceUnion n).card = n - 1 := by
  have hd_ge {d : ℕ} (hd : d ∈ ceDivs n) : 2 ≤ d := (Finset.mem_filter.mp hd).2
  by_cases h12 : 12 ∣ n
  · have h4 : 4 ∈ ceDivs n := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd_trans (by decide : 4 ∣ 12) h12, by omega⟩, by omega⟩
    have h6 : 6 ∈ ceDivs n := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd_trans (by decide : 6 ∣ 12) h12, by omega⟩, by omega⟩
    have h12_mem : 12 ∈ ceDivs n := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨h12, by omega⟩, by omega⟩
    let D' := ((ceDivs n).erase 6).erase 4
    have hsplit : ceUnion n = (ceBlock 4 ∪ ceBlock 6) ∪ D'.biUnion ceBlock := by
      ext m; simp only [ceUnion, Finset.mem_union, Finset.mem_biUnion, D', Finset.mem_erase]
      refine ⟨fun ⟨d, hd, hm⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hd6 : d = 6
        · exact Or.inl (Or.inr (hd6 ▸ hm))
        · by_cases hd4 : d = 4
          · exact Or.inl (Or.inl (hd4 ▸ hm))
          · exact Or.inr ⟨d, ⟨hd4, hd6, hd⟩, hm⟩
      · rcases h with (hm4 | hm6) | ⟨d, ⟨_, _, hd⟩, hm⟩
        exacts [⟨4, h4, hm4⟩, ⟨6, h6, hm6⟩, ⟨d, hd, hm⟩]
    have hdisj_top : Disjoint (ceBlock 4 ∪ ceBlock 6) (D'.biUnion ceBlock) :=
      Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
        obtain ⟨d, hd, hmd⟩ := Finset.mem_biUnion.mp hm2
        have hd4 := Finset.ne_of_mem_erase hd
        have hd6 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
        have hdD := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)
        rcases eq_or_ne m 0 with rfl | hm0
        · rcases zero_mem_ceBlock_iff.mp hmd with h | h <;> contradiction
        · rcases Finset.mem_union.mp hm1 with hm4 | hm6
          · exact hd4 (ceBlock_eq_of_mem_nz (hd_ge hdD) (by omega) hmd hm4 hm0)
          · exact hd6 (ceBlock_eq_of_mem_nz (hd_ge hdD) (by omega) hmd hm6 hm0)
    have hdisj_D' : (D' : Set ℕ).PairwiseDisjoint ceBlock := fun d₁ hd₁ d₂ hd₂ hne ↦
      Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
        have h1d := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_coe.mp hd₁))
        have h2d := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_coe.mp hd₂))
        rcases eq_or_ne m 0 with rfl | hm0
        · have h14 := Finset.ne_of_mem_erase (Finset.mem_coe.mp hd₁)
          have h16 := Finset.ne_of_mem_erase
            (Finset.mem_of_mem_erase (Finset.mem_coe.mp hd₁))
          rcases zero_mem_ceBlock_iff.mp hm₁ with h | h <;> contradiction
        · exact hne (ceBlock_eq_of_mem_nz (hd_ge h1d) (hd_ge h2d) hm₁ hm₂ hm0)
    have h12D' : 12 ∈ D' :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, h12_mem⟩⟩
    have hsum_D' : ∑ d ∈ D', (ceBlock d).card =
        (ceBlock 12).card + ∑ d ∈ D'.erase 12, Nat.totient d := by
      rw [← Finset.add_sum_erase D' (fun d ↦ (ceBlock d).card) h12D']
      refine congrArg ((ceBlock 12).card + ·) (Finset.sum_congr rfl fun d hd ↦ ?_)
      have hd' := Finset.mem_erase.mp hd
      exact ceBlock_card (hd_ge (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd'.2))) hd'.1
    have htot_split : ∑ d ∈ ceDivs n, Nat.totient d =
        Nat.totient 4 + Nat.totient 6 + Nat.totient 12 + ∑ d ∈ D'.erase 12, Nat.totient d := by
      have h4_n6 : 4 ∈ (ceDivs n).erase 6 := Finset.mem_erase.mpr ⟨by omega, h4⟩
      rw [← Finset.add_sum_erase _ Nat.totient h6,
        ← Finset.add_sum_erase _ Nat.totient h4_n6]
      change Nat.totient 6 + (Nat.totient 4 + ∑ d ∈ D', Nat.totient d) = _
      rw [← Finset.add_sum_erase D' Nat.totient h12D']; ring
    have hc46 : (ceBlock 4 ∪ ceBlock 6).card = 3 := by unfold ceBlock; decide
    have hc12 : (ceBlock 12).card = 5 := by unfold ceBlock; decide
    have ht4612 : Nat.totient 4 + Nat.totient 6 + Nat.totient 12 = 8 := by decide
    rw [hsplit, Finset.card_union_of_disjoint hdisj_top, Finset.card_biUnion hdisj_D',
      hsum_D', hc46, hc12]
    linarith [sum_ceDivs_totient hn, htot_split, ht4612]
  · have hdisj : (ceDivs n : Set ℕ).PairwiseDisjoint ceBlock := fun d₁ hd₁ d₂ hd₂ hne ↦
      Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
        rcases eq_or_ne m 0 with rfl | hm0
        · rcases zero_mem_ceBlock_iff.mp hm₁ with h₁ | h₁ <;>
            rcases zero_mem_ceBlock_iff.mp hm₂ with h₂ | h₂
          · exact hne (h₁.trans h₂.symm)
          · subst h₁; subst h₂
            have hd1 : 4 ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1
            have hd2 : 6 ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1
            exact h12 (by simpa [show Nat.lcm 4 6 = 12 by decide] using Nat.lcm_dvd hd1 hd2)
          · subst h₁; subst h₂
            have hd1 : 6 ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1
            have hd2 : 4 ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1
            exact h12 (by simpa [show Nat.lcm 4 6 = 12 by decide] using Nat.lcm_dvd hd2 hd1)
          · exact hne (h₁.trans h₂.symm)
        · exact hne (ceBlock_eq_of_mem_nz (hd_ge hd₁) (hd_ge hd₂) hm₁ hm₂ hm0)
    have hcard_sum : (ceUnion n).card = ∑ d ∈ ceDivs n, Nat.totient d := by
      rw [ceUnion, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun d hd ↦ ceBlock_card (hd_ge hd) fun h12d ↦ ?_
      subst h12d; exact h12 (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    exact hcard_sum.trans (sum_ceDivs_totient hn)

private lemma natDegree_cePoly (n : ℕ) : (cePoly n).natDegree = (ceUnion n).card := by
  classical
  have himg : cePoly n = ∏ r ∈ (ceUnion n).image (Nat.cast : ℕ → ℝ), (X - C r) := by
    rw [cePoly, Finset.prod_image fun a _ b _ h ↦ Nat.cast_injective h]
  rw [himg, natDegree_prod _ _ fun r _ ↦ X_sub_C_ne_zero r]
  simp [Finset.card_image_of_injective _ Nat.cast_injective]

private lemma eval_cePoly_eq_zero_iff (n : ℕ) (r : ℝ) :
    (cePoly n).eval r = 0 ↔ ∃ m ∈ ceUnion n, (m : ℝ) = r := by
  rw [cePoly, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-- Erratum to Proposition 2.2 (`\label{pr2.2}`, `arXiv:2212.11280v1`):
(1) With the literal divisor condition `d ∣ n` (which includes `d = n`), the filtered root set is
empty for every `h : ℕ → ℝ[X]` at `n = 2` (`0 ≠ Nat.totient 2`);
(2) Even after restricting to proper divisors `1 < d ∧ d < n`, the three hypotheses of Proposition
2.2 do not imply the conclusion: there exists `h : ℕ → ℝ[X]` satisfying degree `n - 1`,
`n - 1` distinct real roots, and `h n₁ ∣ h n₂ ↔ n₁ ∣ n₂` for all `n₁, n₂ ≥ 2`, yet failing the
totient count at `n = 12` (`5 ≠ Nat.totient 12`). -/
theorem proposition2_2_counterexample :
    (∀ h : ℕ → ℝ[X],
      {r : ℝ | (h 2).eval r = 0 ∧ ∀ d : ℕ, d ∣ 2 → (h d).eval r ≠ 0}.ncard ≠
        Nat.totient 2) ∧
    ∃ h : ℕ → ℝ[X],
      (∀ n ≥ 2, (h n).natDegree = n - 1) ∧
      (∀ n ≥ 2, {r : ℝ | (h n).eval r = 0}.ncard = n - 1) ∧
      (∀ n₁ ≥ 2, ∀ n₂ ≥ 2, h n₁ ∣ h n₂ ↔ n₁ ∣ n₂) ∧
      {r : ℝ | (h 12).eval r = 0 ∧ ∀ d : ℕ, d ∣ 12 → 1 < d → d < 12 →
        (h d).eval r ≠ 0}.ncard = 5 ∧
      {r : ℝ | (h 12).eval r = 0 ∧ ∀ d : ℕ, d ∣ 12 → 1 < d → d < 12 →
        (h d).eval r ≠ 0}.ncard ≠ Nat.totient 12 := by
  refine ⟨fun h ↦ ?_, cePoly, fun n hn ↦ ?_, fun n hn ↦ ?_, fun n₁ hn₁ n₂ hn₂ ↦ ?_, ?_⟩
  · have hemp : {r : ℝ | (h 2).eval r = 0 ∧ ∀ d : ℕ, d ∣ 2 → (h d).eval r ≠ 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun r ⟨hr0, hr_dvd⟩ ↦ hr_dvd 2 dvd_rfl hr0
    rw [hemp, Set.ncard_empty]
    decide
  · rw [natDegree_cePoly, ceUnion_card hn]
  · have hset : {r : ℝ | (cePoly n).eval r = 0} = (Nat.cast : ℕ → ℝ) '' ↑(ceUnion n) := by
      ext r; simp [eval_cePoly_eq_zero_iff]
    rw [hset, Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset,
      ceUnion_card hn]
  · refine ⟨fun hdvd ↦ ?_, fun hdvd ↦ ?_⟩
    · have hw : n₁ ^ 2 + 1 ∈ ceUnion n₁ := Finset.mem_biUnion.mpr ⟨n₁,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩, hn₁⟩, ceBlock_witness hn₁⟩
      have hev : (cePoly n₂).eval ((n₁ ^ 2 + 1 : ℕ) : ℝ) = 0 :=
        eval_eq_zero_of_dvd_of_eval_eq_zero hdvd ((eval_cePoly_eq_zero_iff n₁ _).mpr ⟨_, hw, rfl⟩)
      obtain ⟨m, hmU, hm_eq⟩ := (eval_cePoly_eq_zero_iff n₂ _).mp hev
      have hm_val : m = n₁ ^ 2 + 1 := Nat.cast_injective hm_eq
      obtain ⟨d, hd, hmd⟩ := Finset.mem_biUnion.mp hmU
      have hdn : d ∣ n₂ := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hd2 : 2 ≤ d := (Finset.mem_filter.mp hd).2
      have hdeq : d = n₁ := ceBlock_eq_of_mem_nz hd2 hn₁ (hm_val ▸ hmd) (ceBlock_witness hn₁)
        (by positivity)
      exact hdeq ▸ hdn
    · refine Finset.prod_dvd_prod_of_subset _ _ _ fun m hm ↦ ?_
      obtain ⟨d, hd, hmd⟩ := Finset.mem_biUnion.mp hm
      have hd' := Finset.mem_filter.mp hd
      exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd'.1).1 hdvd, by omega⟩, hd'.2⟩,
        hmd⟩
  · have hset : {r : ℝ | (cePoly 12).eval r = 0 ∧ ∀ d : ℕ, d ∣ 12 → 1 < d → d < 12 →
        (cePoly d).eval r ≠ 0} = (Nat.cast : ℕ → ℝ) '' ↑(ceBlock 12) := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe]
      refine ⟨fun ⟨hr12, hnot⟩ ↦ ?_, fun ⟨m, hm12, hmr⟩ ↦ ?_⟩
      · obtain ⟨m, hmU, hmr⟩ := (eval_cePoly_eq_zero_iff 12 r).mp hr12
        obtain ⟨d, hd, hmd⟩ := Finset.mem_biUnion.mp hmU
        have hd' := Finset.mem_filter.mp hd
        have hd12 : d ∣ 12 := (Nat.mem_divisors.mp hd'.1).1
        have hd_le : d ≤ 12 := Nat.le_of_dvd (by omega) hd12
        rcases eq_or_lt_of_le hd_le with rfl | hdlt
        · exact ⟨m, hmd, hmr⟩
        · exfalso; refine hnot d hd12 hd'.2 hdlt ((eval_cePoly_eq_zero_iff d r).mpr ⟨m, ?_, hmr⟩)
          exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩, hd'.2⟩, hmd⟩
      · refine ⟨(eval_cePoly_eq_zero_iff 12 r).mpr ⟨m, Finset.mem_biUnion.mpr ⟨12,
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩, by omega⟩,
          hm12⟩, hmr⟩, ?_⟩
        intro d hd12 hd1 hd12_lt hd0
        obtain ⟨m', hm'U, hm'r⟩ := (eval_cePoly_eq_zero_iff d r).mp hd0
        have hmm : m' = m := Nat.cast_injective (hm'r.trans hmr.symm)
        obtain ⟨d', hd', hm'd'⟩ := Finset.mem_biUnion.mp hm'U
        have hd'2 : 2 ≤ d' := (Finset.mem_filter.mp hd').2
        have hm0 : m ≠ 0 := by unfold ceBlock at hm12; simp at hm12; omega
        have heqd : d' = 12 := ceBlock_eq_of_mem_nz hd'2 (by omega) (hmm ▸ hm'd') hm12 hm0
        have hd'd : d' ≤ d := Nat.le_of_dvd (by omega)
          (Nat.mem_divisors.mp (Finset.mem_filter.mp hd').1).1
        omega
    have hc12 : (ceBlock 12).card = 5 := by unfold ceBlock; decide
    have hcard5 : {r : ℝ | (cePoly 12).eval r = 0 ∧ ∀ d : ℕ, d ∣ 12 → 1 < d → d < 12 →
        (cePoly d).eval r ≠ 0}.ncard = 5 := by
      rw [hset, Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset, hc12]
    exact ⟨hcard5, by rw [hcard5]; decide⟩

/-- Repaired Proposition 2.2: restricting to proper divisors `1 < d < n` and
adding gcd-root closedness (`∀ d₁ ≥ 2, d₂ ≥ 2, r`, common roots are roots of `h (gcd d₁ d₂)`
with `2 ≤ gcd d₁ d₂`) restores the exact Euler totient count for all `n ≥ 2`. -/
theorem proposition2_2_repaired (h : ℕ → ℝ[X])
    (hcard : ∀ n ≥ 2, {r : ℝ | (h n).eval r = 0}.ncard = n - 1)
    (hdvd : ∀ n₁ ≥ 2, ∀ n₂ ≥ 2, h n₁ ∣ h n₂ ↔ n₁ ∣ n₂)
    (hgcd : ∀ d₁ ≥ 2, ∀ d₂ ≥ 2, ∀ r : ℝ,
      (h d₁).eval r = 0 → (h d₂).eval r = 0 →
      2 ≤ Nat.gcd d₁ d₂ ∧ (h (Nat.gcd d₁ d₂)).eval r = 0) :
    ∀ n ≥ 2,
      {r : ℝ | (h n).eval r = 0 ∧ ∀ d : ℕ, d ∣ n → 1 < d → d < n →
        (h d).eval r ≠ 0}.ncard = Nat.totient n := by
  classical
  let R (k : ℕ) : Set ℝ := {r : ℝ | (h k).eval r = 0}
  let M (k : ℕ) : Set ℝ :=
    {r : ℝ | (h k).eval r = 0 ∧ ∀ d : ℕ, d ∣ k → 1 < d → d < k → (h d).eval r ≠ 0}
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let D : Finset ℕ := ceDivs n
    have hD_mem {d : ℕ} (hd : d ∈ D) : d ∣ n ∧ 2 ≤ d :=
      ⟨(Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1, (Finset.mem_filter.mp hd).2⟩
    have hM_fin {d : ℕ} (hd : 2 ≤ d) : (M d).Finite :=
      ((Set.finite_of_ncard_ne_zero (by rw [hcard d hd]; omega) : (R d).Finite)).subset
        fun _ hr ↦ hr.1
    have hpart : R n = ⋃ d ∈ D, M d := by
      ext r; simp only [R, M, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      refine ⟨fun hr ↦ ?_, fun ⟨d, hd, hr, _⟩ ↦ ?_⟩
      · let S := D.filter fun d ↦ (h d).eval r = 0
        have hnS : n ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩, hn⟩, hr⟩
        let d₀ := S.min' ⟨n, hnS⟩
        have hd₀S := Finset.min'_mem S ⟨n, hnS⟩
        refine ⟨d₀, (Finset.mem_filter.mp hd₀S).1, (Finset.mem_filter.mp hd₀S).2,
          fun d hdd₀ hd1 hdd₀_lt hrd ↦ ?_⟩
        have hdD : d ∈ D := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨dvd_trans hdd₀ (hD_mem (Finset.mem_filter.mp hd₀S).1).1, by omega⟩, hd1⟩
        exact absurd (Finset.min'_le S d (Finset.mem_filter.mpr ⟨hdD, hrd⟩)) (not_le.mpr hdd₀_lt)
      · exact eval_eq_zero_of_dvd_of_eval_eq_zero ((hdvd d (hD_mem hd).2 n hn).mpr
          (hD_mem hd).1) hr
    have hdisj : (D : Set ℕ).PairwiseDisjoint M := fun d₁ hd₁ d₂ hd₂ hne ↦
      Set.disjoint_left.mpr fun r hr₁ hr₂ ↦ by
        obtain ⟨hg2, hgr⟩ := hgcd d₁ (hD_mem hd₁).2 d₂ (hD_mem hd₂).2 r hr₁.1 hr₂.1
        set g := Nat.gcd d₁ d₂
        have hg_lt₁ : g ≤ d₁ := Nat.le_of_dvd (by have := (hD_mem hd₁).2; omega)
          (Nat.gcd_dvd_left d₁ d₂)
        have hg_lt₂ : g ≤ d₂ := Nat.le_of_dvd (by have := (hD_mem hd₂).2; omega)
          (Nat.gcd_dvd_right d₁ d₂)
        rcases eq_or_lt_of_le hg_lt₁ with h1 | h1
        · rcases eq_or_lt_of_le hg_lt₂ with h2 | h2
          · exact hne (h1.symm.trans h2)
          · exact hr₂.2 g (Nat.gcd_dvd_right d₁ d₂) hg2 h2 hgr
        · exact hr₁.2 g (Nat.gcd_dvd_left d₁ d₂) hg2 h1 hgr
    let Mfin (d : ℕ) : Finset ℝ := if hd : 2 ≤ d then (hM_fin hd).toFinset else ∅
    have hMfin_card {d : ℕ} (hd : 2 ≤ d) : (Mfin d).card = (M d).ncard := by
      simp [Mfin, hd, Set.ncard_eq_toFinset_card _ (hM_fin hd)]
    have hR_coe : R n = ↑(D.biUnion Mfin) := by
      rw [hpart]; ext r
      simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, exists_prop]
      refine ⟨fun ⟨d, hd, hr⟩ ↦ ⟨d, hd, by simp [Mfin, (hD_mem hd).2, hr]⟩,
        fun ⟨d, hd, hr⟩ ↦ ⟨d, hd, by simpa [Mfin, (hD_mem hd).2] using hr⟩⟩
    have hR_card : (R n).ncard = ∑ d ∈ D, (M d).ncard := by
      rw [hR_coe, Set.ncard_coe_finset, Finset.card_biUnion fun d₁ hd₁ d₂ hd₂ hne ↦
        Finset.disjoint_coe.mp (by
          have h1 := hD_mem hd₁; have h2 := hD_mem hd₂
          simpa [Mfin, h1.2, h2.2] using hdisj hd₁ hd₂ hne)]
      exact Finset.sum_congr rfl fun d hd ↦ hMfin_card (hD_mem hd).2
    have hnD : n ∈ D := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩, hn⟩
    have hsum_M : ∑ d ∈ D, (M d).ncard = (M n).ncard + ∑ d ∈ D.erase n, Nat.totient d := by
      rw [← Finset.add_sum_erase D (fun d ↦ (M d).ncard) hnD]
      refine congrArg ((M n).ncard + ·) (Finset.sum_congr rfl fun d hd ↦ ?_)
      have hd' := Finset.mem_erase.mp hd
      have hdn := hD_mem hd'.2
      exact ih d (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdn.1) hd'.1) hdn.2
    have htot_sum : n = 1 + Nat.totient n + ∑ d ∈ D.erase n, Nat.totient d := by
      have hnot1 : 1 ∉ D := by simp [D, ceDivs]
      have htot := Nat.sum_totient n
      rw [divisors_eq_insert_one hn, Finset.sum_insert hnot1, Nat.totient_one,
        ← Finset.add_sum_erase D Nat.totient hnD] at htot
      omega
    have hRn : (R n).ncard = n - 1 := hcard n hn
    change (M n).ncard = Nat.totient n
    omega

private lemma pBifPoly_root_imp_of_dvd {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hdvd : n₁ ∣ n₂) {r : ℝ} (hr : (pBifPoly n₁).eval r = 0) : (pBifPoly n₂).eval r = 0 := by
  obtain ⟨j, hj0, hjl, hju, rfl⟩ := (eval_pBifPoly_eq_zero_iff hn₁).mp hr
  obtain ⟨k, rfl⟩ := hdvd
  have hk : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn₂
  refine (eval_pBifPoly_eq_zero_iff hn₂).mpr ⟨j * (k : ℤ), mul_ne_zero hj0 (by omega), ?_, ?_, ?_⟩
  · push_cast; nlinarith
  · push_cast; nlinarith
  · have hn1_pos : (n₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : n₁ ≠ 0)
    have hk_pos : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    push_cast; field_simp [hn1_pos, hk_pos]

private lemma pBifPoly_splits_prod {n : ℕ} (hn : 1 ≤ n) :
    pBifPoly n = C (pBifPoly n).leadingCoeff * ((pBifPoly n).roots.map (X - C ·)).prod ∧
      (pBifPoly n).roots.Nodup := by
  have hS : {r : ℝ | (pBifPoly n).eval r = 0} = ↑(pBifPoly n).roots.toFinset := by
    ext r; simp [mem_roots (pBifPoly_ne_zero hn), IsRoot.def]
  have hc_fin : (pBifPoly n).roots.toFinset.card = n - 1 := by
    have hc := ncard_roots_pBifPoly hn
    rwa [hS, Set.ncard_coe_finset] at hc
  have hle : (pBifPoly n).roots.toFinset.card ≤ (pBifPoly n).roots.card :=
    Multiset.toFinset_card_le _
  have hdeg : (pBifPoly n).roots.card ≤ (pBifPoly n).natDegree := card_roots' _
  have hnd : (pBifPoly n).natDegree = n - 1 := natDegree_pBifPoly hn
  have heq_card : (pBifPoly n).roots.card = (pBifPoly n).natDegree := by omega
  have hsp : (pBifPoly n).Splits := splits_iff_card_roots.mpr heq_card
  exact ⟨hsp.eq_prod_roots, Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)⟩

/-- Divisibility characterization `pBifPoly n₁ ∣ pBifPoly n₂ ↔ n₁ ∣ n₂` for `n₁, n₂ ≥ 2`. -/
theorem pBifPoly_dvd_iff {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) :
    pBifPoly n₁ ∣ pBifPoly n₂ ↔ n₁ ∣ n₂ := by
  refine ⟨fun hdvd ↦ ?_, fun hdvd ↦ ?_⟩
  · have hr1 : (pBifPoly n₁).eval (2 * sin (1 * π / (n₁ : ℝ))) = 0 :=
      (eval_pBifPoly_eq_zero_iff (by omega)).mpr ⟨1, by omega, by omega, by omega, by simp⟩
    have hr2 := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hr1
    obtain ⟨j, _, hjl, hju, hj_eq⟩ := (eval_pBifPoly_eq_zero_iff (by omega)).mp hr2
    have hn1_pos : (0 : ℝ) < n₁ := by exact_mod_cast (by omega : 0 < n₁)
    have hn2_pos : (0 : ℝ) < n₂ := by exact_mod_cast (by omega : 0 < n₂)
    have hm1 : 1 * π / (n₁ : ℝ) ∈ Icc (-(π / 2)) (π / 2) :=
      ⟨by have : 0 ≤ 1 * π / (n₁ : ℝ) := by positivity
          linarith [pi_pos],
        (div_le_iff₀ hn1_pos).mpr (by
          nlinarith [pi_pos, (show (2 : ℝ) ≤ n₁ by exact_mod_cast hn₁)])⟩
    have hm2 : (j : ℝ) * π / (n₂ : ℝ) ∈ Icc (-(π / 2)) (π / 2) :=
      ⟨(le_div_iff₀ hn2_pos).mpr (by
          nlinarith [pi_pos, (show -(n₂ : ℝ) < 2 * j by exact_mod_cast hjl)]),
        (div_le_iff₀ hn2_pos).mpr (by
          nlinarith [pi_pos, (show 2 * (j : ℝ) ≤ n₂ by exact_mod_cast hju)])⟩
    have hang := strictMonoOn_sin.injOn hm1 hm2 (by linarith)
    have hmul : (n₂ : ℝ) = (j : ℝ) * n₁ := by
      have h' := congrArg (· * (n₁ : ℝ) * n₂ / π) hang
      field_simp [hn1_pos.ne', hn2_pos.ne', pi_ne_zero] at h'; linarith
    have hint : (n₂ : ℤ) = j * (n₁ : ℤ) := by exact_mod_cast hmul
    exact Int.natCast_dvd_natCast.mp ⟨j, by linarith⟩
  · obtain ⟨hprod, hnd⟩ := pBifPoly_splits_prod (by omega : 1 ≤ n₁)
    have hu : IsUnit (C (pBifPoly n₁).leadingCoeff) :=
      isUnit_C.mpr (leadingCoeff_ne_zero.mpr (pBifPoly_ne_zero (by omega))).isUnit
    rw [hprod, hu.mul_left_dvd,
      Multiset.prod_X_sub_C_dvd_iff_le_roots (pBifPoly_ne_zero (by omega)),
      (Multiset.le_iff_subset hnd)]
    intro r hr
    rw [mem_roots (pBifPoly_ne_zero (by omega)), IsRoot.def] at hr ⊢
    exact pBifPoly_root_imp_of_dvd (by omega) (by omega) hdvd hr

/-- Divisibility characterization `qBifPoly n₁ ∣ qBifPoly n₂ ↔ n₁ ∣ n₂` for `n₁, n₂ ≥ 2`. -/
theorem qBifPoly_dvd_iff {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) :
    qBifPoly n₁ ∣ qBifPoly n₂ ↔ n₁ ∣ n₂ := by
  have hcomp (p q : ℝ[X]) : p.comp (-X) ∣ q.comp (-X) ↔ p ∣ q := by
    refine ⟨fun ⟨r, hr⟩ ↦ ⟨r.comp (-X), ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r.comp (-X), by
      rw [hr, mul_comp]⟩⟩
    have h1 := congrArg (fun f : ℝ[X] ↦ f.comp (-X)) hr
    simpa only [mul_comp, Polynomial.comp_assoc, neg_comp, X_comp, neg_neg, comp_X] using h1
  rw [qBifPoly_def, qBifPoly_def, hcomp]
  exact pBifPoly_dvd_iff hn₁ hn₂

/-- Gcd-root closedness for `pBifPoly`: any common real root of `pBifPoly d₁` and `pBifPoly d₂`
(`d₁, d₂ ≥ 2`) satisfies `2 ≤ gcd d₁ d₂` and is a root of `pBifPoly (gcd d₁ d₂)`. -/
theorem pBifPoly_gcd_root {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) {r : ℝ}
    (hr₁ : (pBifPoly d₁).eval r = 0) (hr₂ : (pBifPoly d₂).eval r = 0) :
    2 ≤ Nat.gcd d₁ d₂ ∧ (pBifPoly (Nat.gcd d₁ d₂)).eval r = 0 := by
  obtain ⟨j₁, hj₁0, hj₁l, hj₁u, rfl⟩ := (eval_pBifPoly_eq_zero_iff (by omega)).mp hr₁
  obtain ⟨j₂, hj₂0, hj₂l, hj₂u, hr_eq⟩ := (eval_pBifPoly_eq_zero_iff (by omega)).mp hr₂
  have hd1_pos : (0 : ℝ) < d₁ := by exact_mod_cast (by omega : 0 < d₁)
  have hd2_pos : (0 : ℝ) < d₂ := by exact_mod_cast (by omega : 0 < d₂)
  have hm1 : (j₁ : ℝ) * π / d₁ ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨(le_div_iff₀ hd1_pos).mpr (by
        nlinarith [pi_pos, (show -(d₁ : ℝ) < 2 * j₁ by exact_mod_cast hj₁l)]),
      (div_le_iff₀ hd1_pos).mpr (by
        nlinarith [pi_pos, (show 2 * (j₁ : ℝ) ≤ d₁ by exact_mod_cast hj₁u)])⟩
  have hm2 : (j₂ : ℝ) * π / d₂ ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨(le_div_iff₀ hd2_pos).mpr (by
        nlinarith [pi_pos, (show -(d₂ : ℝ) < 2 * j₂ by exact_mod_cast hj₂l)]),
      (div_le_iff₀ hd2_pos).mpr (by
        nlinarith [pi_pos, (show 2 * (j₂ : ℝ) ≤ d₂ by exact_mod_cast hj₂u)])⟩
  have hang := strictMonoOn_sin.injOn hm1 hm2 (by linarith)
  have hmul : j₁ * (d₂ : ℤ) = j₂ * (d₁ : ℤ) := by
    have h' := congrArg (· * (d₁ : ℝ) * d₂ / π) hang
    field_simp [hd1_pos.ne', hd2_pos.ne', pi_ne_zero] at h'
    exact_mod_cast (by linarith : (j₁ : ℝ) * d₂ = j₂ * d₁)
  set g := Nat.gcd d₁ d₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ (by omega)
  let a := d₁ / g; let b := d₂ / g
  have hda : d₁ = g * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)).symm
  have hdb : d₂ = g * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)).symm
  have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d₁ d₂)) hg_pos
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hab_mul : j₁ * (b : ℤ) = j₂ * (a : ℤ) := by
    have hmul' : (g : ℤ) * (j₁ * (b : ℤ)) = (g : ℤ) * (j₂ * (a : ℤ)) := by
      have h1 : (d₁ : ℤ) = (g : ℤ) * (a : ℤ) := by exact_mod_cast hda
      have h2 : (d₂ : ℤ) = (g : ℤ) * (b : ℤ) := by exact_mod_cast hdb
      calc (g : ℤ) * (j₁ * (b : ℤ)) = j₁ * ((g : ℤ) * (b : ℤ)) := by ring
        _ = j₁ * (d₂ : ℤ) := by rw [← h2]
        _ = j₂ * (d₁ : ℤ) := hmul
        _ = j₂ * ((g : ℤ) * (a : ℤ)) := by rw [h1]
        _ = (g : ℤ) * (j₂ * (a : ℤ)) := by ring
    exact mul_left_cancel₀ (by exact_mod_cast hg_pos.ne') hmul'
  have hadvd : (a : ℤ) ∣ j₁ :=
    (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_right ⟨j₂, hab_mul.trans (mul_comm _ _)⟩
  obtain ⟨j', hj'⟩ := hadvd
  have hj'0 : j' ≠ 0 := fun h0 ↦ hj₁0 (by simp [hj', h0])
  have ha_z : (0 : ℤ) < a := by exact_mod_cast ha_pos
  have hj'l : -(g : ℤ) < 2 * j' := by
    have h1 : -((g : ℤ) * a) < 2 * ((a : ℤ) * j') := by
      have : (d₁ : ℤ) = (g : ℤ) * a := by exact_mod_cast hda
      linarith
    nlinarith
  have hj'u : 2 * j' ≤ (g : ℤ) := by
    have h1 : 2 * ((a : ℤ) * j') ≤ (g : ℤ) * a := by
      have : (d₁ : ℤ) = (g : ℤ) * a := by exact_mod_cast hda
      linarith
    nlinarith
  have hg2 : 2 ≤ g := by omega
  refine ⟨hg2, (eval_pBifPoly_eq_zero_iff (by omega)).mpr ⟨j', hj'0, hj'l, hj'u, ?_⟩⟩
  have hdaR : (d₁ : ℝ) = (g : ℝ) * a := by exact_mod_cast hda
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha_pos.ne'
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  rw [hj']; push_cast; rw [hdaR]; field_simp [haR, hgR]

/-- Instantiation of repaired Proposition 2.2 for `pBifPoly`. -/
theorem proposition2_2_pBifPoly : ∀ n ≥ 2,
    {r : ℝ | (pBifPoly n).eval r = 0 ∧ ∀ d : ℕ, d ∣ n → 1 < d → d < n →
      (pBifPoly d).eval r ≠ 0}.ncard = Nat.totient n :=
  proposition2_2_repaired pBifPoly (fun _ hn ↦ ncard_roots_pBifPoly (by omega))
    (fun _ hn₁ _ hn₂ ↦ pBifPoly_dvd_iff hn₁ hn₂)
    fun _ hd₁ _ hd₂ _ hr₁ hr₂ ↦ pBifPoly_gcd_root hd₁ hd₂ hr₁ hr₂

/-- Instantiation of repaired Proposition 2.2 for `qBifPoly`. -/
theorem proposition2_2_qBifPoly : ∀ n ≥ 2,
    {r : ℝ | (qBifPoly n).eval r = 0 ∧ ∀ d : ℕ, d ∣ n → 1 < d → d < n →
      (qBifPoly d).eval r ≠ 0}.ncard = Nat.totient n :=
  proposition2_2_repaired qBifPoly (fun _ hn ↦ ncard_roots_qBifPoly (by omega))
    (fun _ hn₁ _ hn₂ ↦ qBifPoly_dvd_iff hn₁ hn₂) fun d₁ hd₁ d₂ hd₂ r hr₁ hr₂ ↦ by
      rw [eval_qBifPoly] at hr₁ hr₂ ⊢
      exact pBifPoly_gcd_root hd₁ hd₂ hr₁ hr₂

end Papers.arxiv_2212_11280
