module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Lyle Muller, Tung T. Nguyen,
   Nguyễn Duy Tân, "On the Paley graph of a quadratic character", arXiv:2212.02005,
   https://arxiv.org/abs/2212.02005. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization

import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values

/-!
# Generalized Paley Graphs of Quadratic Characters

Formalization of Section 2 of Ján Mináč, Lyle Muller, Tung T. Nguyen, and Nguyễn Duy Tân,
"On the Paley graph of a quadratic character" (`arXiv:2212.02005v2`,
`paley_graph_v2.tex`, lines 230–347).

## Mathematical scope

1. **Fundamental discriminants and Montgomery–Vaughan's classification**:
   the canonical bijection between squarefree integers `m : ℤ` and fundamental discriminants
   `Δ : ℤ` via `TauCeti.Multiquadratic.fundamentalDiscriminant`, the characterization of primitive
   quadratic complex Dirichlet characters `χ : DirichletCharacter ℂ q` via Kronecker symbols of
   unique fundamental discriminants `Δ` (`|Δ| = q`) and squarefree radicands `m`, and basic
   arithmetic consequences (`3 ≤ |Δ|` for `Δ ≠ 1`, `5 ≤ Δ` and `4 ∣ φ(Δ)` for `1 < Δ`).
2. **Generalized Paley digraphs and undirected Paley graphs**:
   `paleyDigraph Δ hΔ` on `ZMod Δ.natAbs` with adjacency `χ_Δ(v - u) = 1`, looplessness
   for `Δ ≠ 1`, asymmetry (`IsOriented`) for `Δ < 0`, symmetry and self-reversibility for
   `0 < Δ`, the undirected simple graph `paleyGraph Δ hΔ hΔ1` for `1 < Δ`,
   identification with `SimpleGraph.circulantGraph`, Cayley digraph isomorphism and
   vertex-transitivity, and explicit row-circulant adjacency matrix formulas.
3. **Regularity and cycle-graph characterization**:
   vanishing of the full-period character sum for `Δ ≠ 1`, regularity of degree
   `Δ.natAbs.totient / 2`, classification `n.totient = 4 ↔ n ∈ {5, 8, 10, 12}`, and the
   characterization showing `paleyGraph Δ hΔ hΔ1` is isomorphic to a cycle graph iff
   `Δ ∈ {5, 8, 12}`.
4. **Concrete examples**:
   verified witnesses for `P_{12}` (2-regular, isomorphic to `cycleGraph 12`), `P_{21}`
   (6-regular, non-isomorphic to any cycle graph), and the oriented digraph `P_{-3}`.

## Main declarations

- `Papers.arxiv_2212_02005.totient_eq_four_iff`
- `Papers.arxiv_2212_02005.isFundamentalDiscr_fundamentalDiscriminant_iff`,
  `Papers.arxiv_2212_02005.existsUnique_squarefree_fundamentalDiscriminant_eq`,
  `Papers.arxiv_2212_02005.squarefreeEquivIsFundamentalDiscr`,
  `Papers.arxiv_2212_02005.two_lt_natAbs_of_isFundamentalDiscr_of_ne_one`,
  `Papers.arxiv_2212_02005.five_le_of_isFundamentalDiscr_of_one_lt`,
  `Papers.arxiv_2212_02005.even_totient_natAbs_of_isFundamentalDiscr_of_ne_one`,
  `Papers.arxiv_2212_02005.two_mul_totient_div_two_of_isFundamentalDiscr_of_ne_one`,
  `Papers.arxiv_2212_02005.four_dvd_totient_of_isFundamentalDiscr_of_one_lt`,
  `Papers.arxiv_2212_02005.sum_fundamentalDiscriminantChar_eq_zero`
- `Papers.arxiv_2212_02005.existsUnique_isFundamentalDiscr_changeLevel_eq`,
  `Papers.arxiv_2212_02005.existsUnique_squarefree_of_isPrimitive_of_isQuadratic`
- `Papers.arxiv_2212_02005.paleyDigraph`, `Papers.arxiv_2212_02005.paleyDigraph_adj`,
  `Papers.arxiv_2212_02005.isLoopless_paleyDigraph`,
  `Papers.arxiv_2212_02005.isOriented_paleyDigraph`,
  `Papers.arxiv_2212_02005.isSymmetric_paleyDigraph`,
  `Papers.arxiv_2212_02005.paleyDigraphIsoCayley`,
  `Papers.arxiv_2212_02005.isVertexTransitive_paleyDigraph`,
  `Papers.arxiv_2212_02005.adjMatrix_paleyDigraph_reindex`,
  `Papers.arxiv_2212_02005.adjMatrix_paleyDigraph_reindex_complex`,
  `Papers.arxiv_2212_02005.isRegularOfDegree_paleyDigraph`
- `Papers.arxiv_2212_02005.paleyGraph`, `Papers.arxiv_2212_02005.toDigraph_paleyGraph`,
  `Papers.arxiv_2212_02005.paleyGraph_eq_circulantGraph`,
  `Papers.arxiv_2212_02005.adjMatrix_paleyGraph_reindex`,
  `Papers.arxiv_2212_02005.adjMatrix_paleyGraph_reindex_complex`,
  `Papers.arxiv_2212_02005.isRegularOfDegree_paleyGraph`,
  `Papers.arxiv_2212_02005.paleyGraph_iso_cycleGraph_iff`,
  `Papers.arxiv_2212_02005.exists_ge_three_paleyGraph_iso_cycleGraph_iff`
- `Papers.arxiv_2212_02005.isFundamentalDiscr_twelve`,
  `Papers.arxiv_2212_02005.isFundamentalDiscr_twentyOne`,
  `Papers.arxiv_2212_02005.isFundamentalDiscr_neg_three`,
  `Papers.arxiv_2212_02005.paleyGraph_twelve_iso_cycleGraph`,
  `Papers.arxiv_2212_02005.paleyGraph_twentyOne_not_iso_cycleGraph`,
  `Papers.arxiv_2212_02005.paleyDigraph_neg_three_witness`

## Source correspondence

- `paley_graph_v2.tex` (Section 2, lines 230–347):
  - Kronecker symbol & quadratic characters (lines 231–285):
    `existsUnique_squarefree_fundamentalDiscriminant_eq`,
    `existsUnique_isFundamentalDiscr_changeLevel_eq`,
    `existsUnique_squarefree_of_isPrimitive_of_isQuadratic`.
  - Generalized Paley graph & circulant matrix (lines 286–324): `paleyDigraph`,
    `paleyGraph`, `paleyGraph_eq_circulantGraph`,
    `adjMatrix_paleyDigraph_reindex_complex`,
    `adjMatrix_paleyGraph_reindex_complex`.
  - Example 2.4 (lines 296–311): `P_{12}` and `P_{21}` witnesses.
  - Proposition 2.5 (lines 327–339): `isRegularOfDegree_paleyDigraph`,
    `isRegularOfDegree_paleyGraph`.
  - Corollary 2.6 (lines 341–346): `paleyGraph_iso_cycleGraph_iff`,
    `exists_ge_three_paleyGraph_iso_cycleGraph_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2212_02005

open Finset SimpleGraph TauCeti TauCeti.Multiquadratic
open scoped Matrix

section TotientClassification

/-- Characterization of positive integers with Euler totient equal to `4`:
`n.totient = 4` if and only if `n ∈ {5, 8, 10, 12}`. -/
theorem totient_eq_four_iff {n : ℕ} :
    n.totient = 4 ↔ n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 12 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl | rfl | rfl) <;> decide⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at h
  have hdvd : ∀ m : ℕ, m ∣ n → m.totient ∣ 4 := fun m hm ↦
    (Nat.totient_dvd_of_dvd hm).trans (h ▸ dvd_rfl)
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  obtain ⟨b, r, hr3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.pos.ne' 3 (by norm_num)
  have hr_ne : r ≠ 0 := fun hr0 ↦ by simp [hr0] at hm
  obtain ⟨c, k, hk5, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hr_ne 5 (by norm_num)
  obtain rfl : k = 1 := by
    refine Nat.eq_one_iff_not_exists_prime_dvd.2 fun p hp hpk ↦ ?_
    have h4 : (p - 1) ∣ 4 := by
      rw [← Nat.totient_prime hp]
      exact hdvd p (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpk _) _) _)
    have hle : p - 1 ≤ 4 := Nat.le_of_dvd (by norm_num) h4
    have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hle : p ≤ 5 := by omega
    have hp2 := hp.two_le
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 := by
      interval_cases p <;> simp_all
    rcases hp_cases with rfl | rfl | rfl
    · exact Nat.not_even_iff_odd.2 hm (even_iff_two_dvd.2
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpk _) _))
    · exact hr3 (dvd_mul_of_dvd_right hpk _)
    · exact hk5 hpk
  have ha : a ≤ 3 := by
    by_contra! ha
    exact absurd (hdvd 16 (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 ha) _)) (by decide)
  have hb : b ≤ 1 := by
    by_contra! hb
    exact absurd (hdvd 9 (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 hb) _) _)) (by decide)
  have hc : c ≤ 1 := by
    by_contra! hc
    exact absurd (hdvd 25 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 5 hc) _) _) _)) (by decide)
  interval_cases a <;> interval_cases b <;> interval_cases c <;> revert h <;> decide

end TotientClassification

section FundamentalDiscriminantBijection

/-- `fundamentalDiscriminant m` equals `1` if and only if `m = 1`. -/
theorem fundamentalDiscriminant_eq_one_iff {m : ℤ} :
    fundamentalDiscriminant m = 1 ↔ m = 1 := by
  rw [fundamentalDiscriminant_def]
  split_ifs <;> omega

/-- `fundamentalDiscriminant m` is a fundamental discriminant if and only if `m` is squarefree. -/
theorem isFundamentalDiscr_fundamentalDiscriminant_iff {m : ℤ} :
    (fundamentalDiscriminant m).IsFundamentalDiscr ↔ Squarefree m := by
  refine ⟨fun hm ↦ ?_, isFundamentalDiscr_fundamentalDiscriminant⟩
  rw [fundamentalDiscriminant_def] at hm
  split_ifs at hm with hmod
  · exact ((Int.isFundamentalDiscr_iff_squarefree.mp hm).resolve_right (by omega)).2
  · exact (Int.isFundamentalDiscr_four_mul.mp hm).1

/-- Every fundamental discriminant `Δ` arises from a unique squarefree integer `m` under
`fundamentalDiscriminant`. -/
theorem existsUnique_squarefree_fundamentalDiscriminant_eq {Δ : ℤ}
    (hΔ : Δ.IsFundamentalDiscr) :
    ∃! m : ℤ, Squarefree m ∧ fundamentalDiscriminant m = Δ := by
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hΔ with ⟨hmod, hsf⟩ | ⟨h4, hsf, hmod⟩
  · refine ⟨Δ, ⟨hsf, fundamentalDiscriminant_of_mod_four_eq_one hmod⟩, fun m ⟨_, hm⟩ ↦ ?_⟩
    rw [fundamentalDiscriminant_def] at hm
    split_ifs at hm with hm4
    · exact hm
    · omega
  · refine ⟨Δ / 4, ⟨hsf, ?_⟩, fun m ⟨_, hm⟩ ↦ ?_⟩
    · rw [fundamentalDiscriminant_of_mod_four_ne_one (by omega)]
      omega
    · rw [fundamentalDiscriminant_def] at hm
      split_ifs at hm with hm4
      · omega
      · omega

/-- Canonical equivalence between squarefree integers and fundamental discriminants via
`fundamentalDiscriminant`. -/
noncomputable def squarefreeEquivIsFundamentalDiscr :
    {m : ℤ // Squarefree m} ≃ {Δ : ℤ // Δ.IsFundamentalDiscr} where
  toFun m := ⟨fundamentalDiscriminant m.1, isFundamentalDiscr_fundamentalDiscriminant m.2⟩
  invFun Δ :=
    ⟨if Δ.1 % 4 = 1 then Δ.1 else Δ.1 / 4, by
      rcases Int.isFundamentalDiscr_iff_squarefree.mp Δ.2 with ⟨hmod, hsf⟩ | ⟨_, hsf, _⟩
      · simpa [hmod] using hsf
      · split_ifs with hmod
        · omega
        · exact hsf⟩
  left_inv m := by
    ext
    dsimp only
    simp only [fundamentalDiscriminant_def]
    split_ifs <;> omega
  right_inv Δ := by
    ext
    dsimp only
    rcases Int.isFundamentalDiscr_iff_squarefree.mp Δ.2 with ⟨hmod, _⟩ | ⟨h4, _, hmod⟩
    · simp [hmod]
    · have hne : Δ.1 % 4 ≠ 1 := by omega
      rw [ite_eq_right hne, fundamentalDiscriminant_of_mod_four_ne_one (by omega)]
      omega

@[simp]
theorem squarefreeEquivIsFundamentalDiscr_apply (m : {m : ℤ // Squarefree m}) :
    (squarefreeEquivIsFundamentalDiscr m : ℤ) = fundamentalDiscriminant m.1 := rfl

@[simp]
theorem squarefreeEquivIsFundamentalDiscr_symm_apply (Δ : {Δ : ℤ // Δ.IsFundamentalDiscr}) :
    (squarefreeEquivIsFundamentalDiscr.symm Δ : ℤ) =
      if Δ.1 % 4 = 1 then Δ.1 else Δ.1 / 4 := rfl

end FundamentalDiscriminantBijection

section ArithmeticConsequences

/-- Every fundamental discriminant `Δ ≠ 1` satisfies `2 < Δ.natAbs` (i.e., `3 ≤ Δ.natAbs`). -/
theorem two_lt_natAbs_of_isFundamentalDiscr_of_ne_one {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (h1 : Δ ≠ 1) : 2 < Δ.natAbs := by
  have hne : Δ ≠ 0 := hΔ.ne_zero
  have hmod : Δ % 4 = 0 ∨ Δ % 4 = 1 := hΔ.emod_four_eq_zero_or_one
  omega

/-- Every positive fundamental discriminant `1 < Δ` satisfies `5 ≤ Δ`. -/
theorem five_le_of_isFundamentalDiscr_of_one_lt {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (h1 : 1 < Δ) : 5 ≤ Δ := by
  have hmod : Δ % 4 = 0 ∨ Δ % 4 = 1 := hΔ.emod_four_eq_zero_or_one
  by_contra! hlt
  have h4 : Δ = 4 := by omega
  subst h4
  exact (hΔ.2.1 1 rfl).2 (by norm_num)

/-- For every fundamental discriminant `Δ ≠ 1`, `Δ.natAbs.totient` is even. -/
theorem even_totient_natAbs_of_isFundamentalDiscr_of_ne_one {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (h1 : Δ ≠ 1) : Even Δ.natAbs.totient :=
  Nat.totient_even (two_lt_natAbs_of_isFundamentalDiscr_of_ne_one hΔ h1)

/-- For every fundamental discriminant `Δ ≠ 1`, `2 * (Δ.natAbs.totient / 2) = Δ.natAbs.totient`.
-/
theorem two_mul_totient_div_two_of_isFundamentalDiscr_of_ne_one {Δ : ℤ}
    (hΔ : Δ.IsFundamentalDiscr) (h1 : Δ ≠ 1) :
    2 * (Δ.natAbs.totient / 2) = Δ.natAbs.totient :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp
    (even_totient_natAbs_of_isFundamentalDiscr_of_ne_one hΔ h1))

/-- For every positive fundamental discriminant `1 < Δ`, `4 ∣ Δ.natAbs.totient`. -/
theorem four_dvd_totient_of_isFundamentalDiscr_of_one_lt {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (h1 : 1 < Δ) : 4 ∣ Δ.natAbs.totient := by
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hΔ with ⟨hmod, hsf⟩ | ⟨h4, hsf, hmod⟩
  · have h5 : 5 ≤ Δ := five_le_of_isFundamentalDiscr_of_one_lt hΔ h1
    set n : ℕ := Δ.natAbs
    have hn_eq : (n : ℤ) = Δ := Int.natAbs_of_nonneg (by omega)
    have hn_sf : Squarefree n := Int.squarefree_natAbs.mpr hsf
    have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
    have hn_mod : n % 4 = 1 := by omega
    by_cases h1p : ∃ p ∈ n.primeFactors, p % 4 = 1
    · obtain ⟨p, hp, hp1⟩ := h1p
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have h4p : 4 ∣ p - 1 := by omega
      rw [← Nat.totient_prime hpp] at h4p
      exact dvd_trans h4p (Nat.totient_dvd_of_dvd hpn)
    · have hall3 : ∀ p ∈ n.primeFactors, p % 4 = 3 := by
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpo : Odd p := hn_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        have hpne1 : p % 4 ≠ 1 := fun h ↦ h1p ⟨p, hp, h⟩
        have : p % 2 = 1 := Nat.odd_iff.mp hpo
        omega
      have hcard : 2 ≤ n.primeFactors.card := by
        by_contra! hlt
        have hn_prod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hn_sf
        interval_cases hcard_eq : n.primeFactors.card
        · rw [Finset.card_eq_zero] at hcard_eq
          simp [hcard_eq] at hn_prod
          omega
        · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard_eq
          have hpn : p = n := by simpa [hp] using hn_prod
          have hp3 := hall3 p (hp ▸ Finset.mem_singleton_self p)
          omega
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < n.primeFactors.card)
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hcop : p.Coprime q := (Nat.coprime_primes hpp hqp).mpr hpq
      have hpqn : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)
      have h4pq : 4 ∣ (p * q).totient := by
        rw [Nat.totient_mul hcop, Nat.totient_prime hpp, Nat.totient_prime hqp]
        have hp2 : 2 ∣ p - 1 := even_iff_two_dvd.mp
          (Nat.Prime.even_sub_one hpp (fun h ↦ by have := hall3 p hp; omega))
        have hq2 : 2 ∣ q - 1 := even_iff_two_dvd.mp
          (Nat.Prime.even_sub_one hqp (fun h ↦ by have := hall3 q hq; omega))
        exact dvd_trans (by norm_num : 4 ∣ 2 * 2) (mul_dvd_mul hp2 hq2)
      exact dvd_trans h4pq (Nat.totient_dvd_of_dvd hpqn)
  · obtain ⟨m, hm⟩ : (4 : ℤ) ∣ Δ := Int.dvd_of_emod_eq_zero h4
    have hm_pos : 0 < m := by omega
    have hm_sf : Squarefree m := by rwa [hm, Int.mul_ediv_cancel_left m four_ne_zero] at hsf
    have hm_mod : m % 4 = 2 ∨ m % 4 = 3 := by
      rwa [hm, Int.mul_ediv_cancel_left m four_ne_zero] at hmod
    have hΔ_abs : Δ.natAbs = 4 * m.natAbs := by
      rw [hm, Int.natAbs_mul]
      norm_num
    rcases hm_mod with hm2 | hm3
    · obtain ⟨k, hk⟩ : (2 : ℤ) ∣ m := by omega
      have hk_odd : Odd k.natAbs := by
        rw [Int.natAbs_odd, Int.odd_iff]
        by_contra hkne
        have h2k : (2 : ℤ) ∣ k := by omega
        obtain ⟨r, rfl⟩ := h2k
        have h4m : m = 2 * 2 * r := by rw [hk]; ring
        exact absurd (hm_sf 2 ⟨r, h4m⟩) (by norm_num [Int.isUnit_iff])
      have hΔ_8 : Δ.natAbs = 8 * k.natAbs := by
        rw [hΔ_abs, hk, Int.natAbs_mul]
        norm_num
        ring
      have hcop : Nat.Coprime 8 k.natAbs :=
        (Nat.coprime_two_left.mpr hk_odd).pow_left 3
      rw [hΔ_8, Nat.totient_mul hcop, show Nat.totient 8 = 4 by decide]
      exact dvd_mul_right 4 _
    · have hm_odd : Odd m.natAbs := Int.natAbs_odd.mpr (Int.odd_iff.mpr (by omega))
      have hm_ge3 : 3 ≤ m.natAbs := by omega
      have hcop : Nat.Coprime 4 m.natAbs :=
        (Nat.coprime_two_left.mpr hm_odd).pow_left 2
      have hmeven : Even m.natAbs.totient := Nat.totient_even (by omega)
      rw [hΔ_abs, Nat.totient_mul hcop, show Nat.totient 4 = 2 by decide]
      obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hmeven
      exact ⟨t, by rw [ht]; ring⟩

end ArithmeticConsequences

section CharacterProperties

/-- Evaluation of `fundamentalDiscriminantCharCast R Δ hΔ` at an integer class is the cast of the
Kronecker symbol `(Δ / a)`. -/
theorem fundamentalDiscriminantCharCast_intCast {R : Type*} [CommRing R] {Δ : ℤ}
    (hΔ : Δ.IsFundamentalDiscr) (a : ℤ) :
    fundamentalDiscriminantCharCast R Δ hΔ a = (kroneckerSym Δ a : R) := by
  rw [fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_intCast]

/-- For any fundamental discriminant `Δ ≠ 1`, the sum of `fundamentalDiscriminantChar Δ hΔ`
over `ZMod Δ.natAbs` vanishes in `ℤ`. -/
theorem sum_fundamentalDiscriminantChar_int_eq_zero {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (h1 : Δ ≠ 1) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    ∑ a : ZMod Δ.natAbs, fundamentalDiscriminantChar Δ hΔ a = 0 := by
  intro _
  exact MulChar.sum_eq_zero_of_ne_one (fundamentalDiscriminantChar_ne_one hΔ h1)

/-- For any fundamental discriminant `Δ ≠ 1`, the sum of `fundamentalDiscriminantChar Δ hΔ`
over `ZMod Δ.natAbs` vanishes in `ℂ`. -/
theorem sum_fundamentalDiscriminantChar_eq_zero {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (h1 : Δ ≠ 1) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    ∑ a : ZMod Δ.natAbs, (fundamentalDiscriminantChar Δ hΔ a : ℂ) = 0 := by
  intro _
  rw [← Int.cast_sum, sum_fundamentalDiscriminantChar_int_eq_zero hΔ h1, Int.cast_zero]

/-- Every fundamental discriminant `Δ` yields a primitive quadratic complex Dirichlet character
`fundamentalDiscriminantCharCast ℂ Δ hΔ` of conductor `|Δ|` matching the Kronecker symbol
`(Δ / ·)`. -/
theorem fundamentalDiscriminantCharCast_isPrimitive_isQuadratic {Δ : ℤ}
    (hΔ : Δ.IsFundamentalDiscr) :
    (fundamentalDiscriminantCharCast ℂ Δ hΔ).IsPrimitive ∧
      (fundamentalDiscriminantCharCast ℂ Δ hΔ).IsQuadratic ∧
      (fundamentalDiscriminantCharCast ℂ Δ hΔ).conductor = Δ.natAbs ∧
      ∀ a : ℤ, fundamentalDiscriminantCharCast ℂ Δ hΔ a = (kroneckerSym Δ a : ℂ) :=
  ⟨isPrimitive_fundamentalDiscriminantCharCast hΔ,
    fundamentalDiscriminantCharCast_isQuadratic hΔ,
    conductor_fundamentalDiscriminantCharCast hΔ,
    fun a ↦ fundamentalDiscriminantCharCast_intCast hΔ a⟩

/-- Every primitive quadratic complex Dirichlet character modulo `q ≠ 0` equals the level-changed
realization `fundamentalDiscriminantCharCast ℂ Δ hΔ` of a unique fundamental discriminant `Δ`
with `Δ.natAbs = q`. -/
theorem existsUnique_isFundamentalDiscr_changeLevel_eq {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    ∃! Δ : ℤ, ∃ (hΔ : Δ.IsFundamentalDiscr) (hq : Δ.natAbs = q),
      χ = DirichletCharacter.changeLevel (dvd_of_eq hq)
        (fundamentalDiscriminantCharCast ℂ Δ hΔ) := by
  obtain ⟨Δ, ⟨hΔ, hq, hval⟩, huniq⟩ :=
    DirichletCharacter.existsUnique_isFundamentalDiscr_of_isPrimitive_of_isQuadratic hprim hquad
  have hchar : ∀ (Δ' : ℤ) (hΔ' : Δ'.IsFundamentalDiscr) (hq' : Δ'.natAbs = q),
      χ = DirichletCharacter.changeLevel (dvd_of_eq hq')
          (fundamentalDiscriminantCharCast ℂ Δ' hΔ') ↔
        ∀ n : ℤ, χ (n : ZMod q) = (kroneckerSym Δ' n : ℂ) := by
    intro Δ' hΔ' hq'
    constructor
    · intro heq n
      rw [heq]
      by_cases hcop : IsCoprime n q
      · rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop,
          fundamentalDiscriminantCharCast_intCast]
      · have hcop' : ¬ IsCoprime n Δ'.natAbs := hq' ▸ hcop
        rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm]),
          eq_comm, Int.cast_eq_zero, kroneckerSym_eq_zero_iff]
        intro hg
        refine hcop' (Int.isCoprime_iff_gcd_eq_one.mpr ?_)
        rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Nat.gcd_comm]
        rw [Int.gcd_eq_natAbs_gcd_natAbs] at hg
        exact hg
    · intro hval'
      have haux : ∀ (m : ℕ) (hm : m = q) (ψ : DirichletCharacter ℂ m),
          (∀ n : ℤ, χ (n : ZMod q) = ψ (n : ZMod m)) →
            χ = DirichletCharacter.changeLevel (dvd_of_eq hm) ψ := by
        rintro m rfl ψ hψ
        rw [DirichletCharacter.changeLevel_self]
        exact MulChar.ext' fun x ↦ by
          obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
          exact hψ n
      exact haux Δ'.natAbs hq' _ fun n ↦ by
        rw [fundamentalDiscriminantCharCast_intCast]
        exact hval' n
  refine ⟨Δ, ⟨hΔ, hq, (hchar Δ hΔ hq).mpr hval⟩, ?_⟩
  rintro Δ' ⟨hΔ', hq', heq'⟩
  exact huniq Δ' ⟨hΔ', hq', (hchar Δ' hΔ' hq').mp heq'⟩

/-- Every primitive quadratic complex Dirichlet character modulo `q ≠ 0` comes from a unique
squarefree integer `m` via the Kronecker symbol of `fundamentalDiscriminant m`. -/
theorem existsUnique_squarefree_of_isPrimitive_of_isQuadratic {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    ∃! m : ℤ, Squarefree m ∧ (fundamentalDiscriminant m).natAbs = q ∧
      ∀ n : ℤ, χ (n : ZMod q) = (kroneckerSym (fundamentalDiscriminant m) n : ℂ) := by
  obtain ⟨Δ, ⟨hΔ, hq, hval⟩, huniq⟩ :=
    DirichletCharacter.existsUnique_isFundamentalDiscr_of_isPrimitive_of_isQuadratic hprim hquad
  obtain ⟨m, ⟨hm_sf, hm_eq⟩, hm_uniq⟩ :=
    existsUnique_squarefree_fundamentalDiscriminant_eq hΔ
  refine ⟨m, ⟨hm_sf, hm_eq ▸ hq, fun n ↦ hm_eq ▸ hval n⟩, ?_⟩
  rintro m' ⟨hm'_sf, hm'_q, hm'_val⟩
  have hΔ' : (fundamentalDiscriminant m').IsFundamentalDiscr :=
    isFundamentalDiscr_fundamentalDiscriminant hm'_sf
  have heq : fundamentalDiscriminant m' = Δ :=
    huniq (fundamentalDiscriminant m') ⟨hΔ', hm'_q, hm'_val⟩
  exact hm_uniq m' ⟨hm'_sf, heq⟩

end CharacterProperties

section PaleyDigraph

/-- The generalized Paley digraph `P_Δ` attached to a fundamental discriminant `Δ`, with vertex set
`ZMod Δ.natAbs` and a directed arc `(u, v)` whenever `χ_Δ(v - u) = 1`. -/
def paleyDigraph (Δ : ℤ) (hΔ : Δ.IsFundamentalDiscr) : Digraph (ZMod Δ.natAbs) where
  Adj u v := fundamentalDiscriminantChar Δ hΔ (v - u) = 1

/-- Definitional unfolding of `paleyDigraph`. -/
lemma paleyDigraph_def (Δ : ℤ) (hΔ : Δ.IsFundamentalDiscr) :
    paleyDigraph Δ hΔ =
      ⟨fun u v ↦ fundamentalDiscriminantChar Δ hΔ (v - u) = 1⟩ := rfl

/-- Adjacency characterization for `paleyDigraph`. -/
@[simp, grind =]
theorem paleyDigraph_adj {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (u v : ZMod Δ.natAbs) :
    (paleyDigraph Δ hΔ).Adj u v ↔ fundamentalDiscriminantChar Δ hΔ (v - u) = 1 := .rfl

instance instDecidableRelPaleyDigraphAdj (Δ : ℤ) (hΔ : Δ.IsFundamentalDiscr) :
    DecidableRel (paleyDigraph Δ hΔ).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = _))

/-- Adjacency in `paleyDigraph Δ hΔ` between integer classes via the Kronecker symbol
`(Δ / (v - u)) = 1`. -/
theorem paleyDigraph_adj_intCast {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (u v : ℤ) :
    (paleyDigraph Δ hΔ).Adj (u : ZMod Δ.natAbs) (v : ZMod Δ.natAbs) ↔
      kroneckerSym Δ (v - u) = 1 := by
  rw [paleyDigraph_adj, ← Int.cast_sub, fundamentalDiscriminantChar_intCast]

/-- For every fundamental discriminant `Δ ≠ 1`, `paleyDigraph Δ hΔ` is loopless. -/
theorem isLoopless_paleyDigraph {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (h1 : Δ ≠ 1) :
    (paleyDigraph Δ hΔ).IsLoopless := by
  intro v hadj
  have hlt := two_lt_natAbs_of_isFundamentalDiscr_of_ne_one hΔ h1
  rw [paleyDigraph_adj, sub_self, DirichletCharacter.map_zero' _ (by omega)] at hadj
  exact zero_ne_one hadj

/-- For every negative fundamental discriminant `Δ < 0`, `paleyDigraph Δ hΔ` is oriented
(asymmetric). -/
theorem isOriented_paleyDigraph {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hneg : Δ < 0) :
    (paleyDigraph Δ hΔ).IsOriented := by
  intro u v huv hvu
  rw [paleyDigraph_adj] at huv hvu
  have hneg1 : fundamentalDiscriminantChar Δ hΔ (-1) = -1 := by
    rw [fundamentalDiscriminantChar_neg_one, Int.sign_eq_neg_one_of_neg hneg]
  have hmul : fundamentalDiscriminantChar Δ hΔ (u - v) = -1 := by
    rw [show u - v = -1 * (v - u) by ring, map_mul, hneg1, huv, mul_one]
  rw [hmul] at hvu
  exact absurd hvu (by norm_num)

/-- For every positive fundamental discriminant `0 < Δ`, `paleyDigraph Δ hΔ` is symmetric. -/
theorem isSymmetric_paleyDigraph {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hpos : 0 < Δ) :
    (paleyDigraph Δ hΔ).IsSymmetric := by
  intro u v huv
  rw [paleyDigraph_adj] at huv ⊢
  have hpos1 : fundamentalDiscriminantChar Δ hΔ (-1) = 1 := by
    rw [fundamentalDiscriminantChar_neg_one, Int.sign_eq_one_of_pos hpos]
  rw [show u - v = -1 * (v - u) by ring, map_mul, hpos1, huv, mul_one]

/-- For every positive fundamental discriminant `0 < Δ`, `paleyDigraph Δ hΔ` equals its converse. -/
@[simp]
theorem reverse_paleyDigraph {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hpos : 0 < Δ) :
    (paleyDigraph Δ hΔ).reverse = paleyDigraph Δ hΔ :=
  Digraph.isSymmetric_iff_reverse_eq.mp (isSymmetric_paleyDigraph hΔ hpos)

/-- Explicit digraph isomorphism from `paleyDigraph Δ hΔ` to the Cayley digraph on
`Multiplicative (ZMod Δ.natAbs)` with connection set `{x | χ_Δ(x.toAdd) = 1}`. -/
def paleyDigraphIsoCayley (Δ : ℤ) (hΔ : Δ.IsFundamentalDiscr) :
    (paleyDigraph Δ hΔ).Iso
      (Digraph.cayley (Multiplicative (ZMod Δ.natAbs))
        {x : Multiplicative (ZMod Δ.natAbs) |
          fundamentalDiscriminantChar Δ hΔ x.toAdd = 1}) where
  toEquiv := Multiplicative.ofAdd
  map_rel_iff' := by
    intro u v
    simp only [Digraph.cayley_adj, Set.mem_ofPred_eq, paleyDigraph_adj]
    change fundamentalDiscriminantChar Δ hΔ (-u + v) = 1 ↔ _
    rw [neg_add_eq_sub]

@[simp]
theorem paleyDigraphIsoCayley_apply (Δ : ℤ) (hΔ : Δ.IsFundamentalDiscr) (u : ZMod Δ.natAbs) :
    paleyDigraphIsoCayley Δ hΔ u = Multiplicative.ofAdd u := rfl

@[simp]
theorem paleyDigraphIsoCayley_symm_apply (Δ : ℤ) (hΔ : Δ.IsFundamentalDiscr)
    (x : Multiplicative (ZMod Δ.natAbs)) :
    (paleyDigraphIsoCayley Δ hΔ).symm x = x.toAdd := rfl

/-- Every generalized Paley digraph is vertex-transitive. -/
theorem isVertexTransitive_paleyDigraph {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) :
    (paleyDigraph Δ hΔ).IsVertexTransitive :=
  (paleyDigraphIsoCayley Δ hΔ).isVertexTransitive_iff.mpr
    (Digraph.isVertexTransitive_cayley _ _)

/-- The adjacency matrix of `paleyDigraph Δ hΔ` reindexed to `Fin Δ.natAbs` is the row-circulant
matrix generated by `j ↦ if χ_Δ(j) = 1 then 1 else 0`. -/
theorem adjMatrix_paleyDigraph_reindex {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (R : Type*)
    [Zero R] [One R] :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    ((paleyDigraph Δ hΔ).adjMatrix R).reindex
        (ZMod.finEquiv Δ.natAbs).symm.toEquiv (ZMod.finEquiv Δ.natAbs).symm.toEquiv =
      Matrix.rowCirculant (fun j : Fin Δ.natAbs ↦
        if fundamentalDiscriminantChar Δ hΔ (ZMod.finEquiv Δ.natAbs j) = 1
          then (1 : R) else 0) := by
  intro _
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Digraph.adjMatrix_apply,
    paleyDigraph_adj, Matrix.rowCirculant_apply]
  change (if fundamentalDiscriminantChar Δ hΔ
      (ZMod.finEquiv Δ.natAbs j - ZMod.finEquiv Δ.natAbs i) = 1 then (1 : R) else 0) = _
  rw [← map_sub]

/-- Over any field `K` of characteristic not `2`, the adjacency matrix of `paleyDigraph Δ hΔ`
reindexed to `Fin Δ.natAbs` is the row-circulant matrix generated by
`j ↦ (1 / 2) * χ_Δ(j) * (χ_Δ(j) + 1)`. -/
theorem adjMatrix_paleyDigraph_reindex_of_two_ne_zero {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    ((paleyDigraph Δ hΔ).adjMatrix K).reindex
        (ZMod.finEquiv Δ.natAbs).symm.toEquiv (ZMod.finEquiv Δ.natAbs).symm.toEquiv =
      Matrix.rowCirculant (fun j : Fin Δ.natAbs ↦
        (1 / 2 : K) * (fundamentalDiscriminantChar Δ hΔ (ZMod.finEquiv Δ.natAbs j) : K) *
          ((fundamentalDiscriminantChar Δ hΔ (ZMod.finEquiv Δ.natAbs j) : K) + 1)) := by
  intro _
  rw [adjMatrix_paleyDigraph_reindex]
  congr 1
  ext j
  rcases fundamentalDiscriminantChar_isQuadratic hΔ (ZMod.finEquiv Δ.natAbs j) with h | h | h
  · simp [h]
  · simp only [h, ↓reduceIte, Int.cast_one]
    rw [mul_one, one_add_one_eq_two, one_div_mul_cancel h2]
  · simp [h]

/-- Over `ℂ`, the adjacency matrix of `paleyDigraph Δ hΔ` reindexed to `Fin Δ.natAbs` is the
row-circulant matrix generated by `j ↦ (1 / 2) * χ_Δ(j) * (χ_Δ(j) + 1)`. -/
theorem adjMatrix_paleyDigraph_reindex_complex {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    ((paleyDigraph Δ hΔ).adjMatrix ℂ).reindex
        (ZMod.finEquiv Δ.natAbs).symm.toEquiv (ZMod.finEquiv Δ.natAbs).symm.toEquiv =
      Matrix.rowCirculant (fun j : Fin Δ.natAbs ↦
        (1 / 2 : ℂ) * (fundamentalDiscriminantChar Δ hΔ (ZMod.finEquiv Δ.natAbs j) : ℂ) *
          ((fundamentalDiscriminantChar Δ hΔ (ZMod.finEquiv Δ.natAbs j) : ℂ) + 1)) :=
  adjMatrix_paleyDigraph_reindex_of_two_ne_zero hΔ (by norm_num)

/-- For every fundamental discriminant `Δ ≠ 1`, the generalized Paley digraph `paleyDigraph Δ hΔ`
is regular of degree `Δ.natAbs.totient / 2` (both outdegree and indegree). -/
theorem isRegularOfDegree_paleyDigraph {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (h1 : Δ ≠ 1) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    (paleyDigraph Δ hΔ).IsRegularOfDegree (Δ.natAbs.totient / 2) := by
  intro _
  let χ := fundamentalDiscriminantChar Δ hΔ
  have hsum : ∑ a : ZMod Δ.natAbs, χ a = 0 := sum_fundamentalDiscriminantChar_int_eq_zero hΔ h1
  have hsq : ∑ a : ZMod Δ.natAbs, χ a ^ 2 = (Δ.natAbs.totient : ℤ) := by
    have hpt : ∀ a : ZMod Δ.natAbs, χ a ^ 2 = if IsUnit a then (1 : ℤ) else 0 := by
      intro a
      by_cases ha : IsUnit a
      · rw [ite_eq_left ha]
        rcases fundamentalDiscriminantChar_isQuadratic hΔ a with h0 | hpos | hneg
        · exact absurd (isUnit_zero_iff.mp (h0 ▸ ha.map χ)) zero_ne_one
        · change χ a = 1 at hpos; simp [hpos]
        · change χ a = -1 at hneg; simp [hneg]
      · rw [ite_eq_right ha, MulChar.map_nonunit χ ha, zero_pow two_ne_zero]
    simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have hcard : #{a : ZMod Δ.natAbs | IsUnit a} = Fintype.card (ZMod Δ.natAbs)ˣ := by
      refine Finset.card_bij (fun a ha ↦ (Finset.mem_filter.mp ha).2.unit)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ by simpa using congrArg Units.val h)
        (fun u _ ↦ ⟨(u : ZMod Δ.natAbs), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩,
          by simp⟩)
    rw [hcard, ZMod.card_units_eq_totient]
  have hcomb : ∑ a : ZMod Δ.natAbs, χ a * (1 + χ a) = (Δ.natAbs.totient : ℤ) := by
    calc ∑ a : ZMod Δ.natAbs, χ a * (1 + χ a)
        = ∑ a : ZMod Δ.natAbs, (χ a + χ a ^ 2) :=
          Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ a : ZMod Δ.natAbs, χ a + ∑ a : ZMod Δ.natAbs, χ a ^ 2 := Finset.sum_add_distrib
      _ = (Δ.natAbs.totient : ℤ) := by rw [hsum, hsq, zero_add]
  have hpt2 : ∀ a : ZMod Δ.natAbs, χ a * (1 + χ a) = if χ a = 1 then (2 : ℤ) else 0 := by
    intro a
    rcases fundamentalDiscriminantChar_isQuadratic hΔ a with h | h | h
    · change χ a = 0 at h; simp [h]
    · change χ a = 1 at h; simp [h]
    · change χ a = -1 at h; simp [h]
  simp_rw [hpt2, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul] at hcomb
  have hcount : #{a : ZMod Δ.natAbs | χ a = 1} = Δ.natAbs.totient / 2 := by
    omega
  intro v
  rw [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  have hout : #{w : ZMod Δ.natAbs | (paleyDigraph Δ hΔ).Adj v w} =
      #{a : ZMod Δ.natAbs | χ a = 1} := by
    refine Finset.card_bij (fun w _ ↦ w - v)
      (fun w hw ↦ by
        rw [Finset.mem_filter] at hw ⊢
        exact ⟨Finset.mem_univ _, hw.2⟩)
      (fun _ _ _ _ h ↦ sub_left_inj.mp h)
      (fun a ha ↦ ⟨a + v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [add_sub_cancel_right] using (Finset.mem_filter.mp ha).2⟩,
        add_sub_cancel_right a v⟩)
  have hin : #{u : ZMod Δ.natAbs | (paleyDigraph Δ hΔ).Adj u v} =
      #{a : ZMod Δ.natAbs | χ a = 1} := by
    refine Finset.card_bij (fun u _ ↦ v - u)
      (fun u hu ↦ by
        rw [Finset.mem_filter] at hu ⊢
        exact ⟨Finset.mem_univ _, hu.2⟩)
      (fun _ _ _ _ h ↦ sub_right_inj.mp h)
      (fun a ha ↦ ⟨v - a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [sub_sub_cancel] using (Finset.mem_filter.mp ha).2⟩,
        sub_sub_cancel v a⟩)
  exact ⟨hout.trans hcount, hin.trans hcount⟩

end PaleyDigraph

section PaleyGraph

/-- The undirected generalized Paley graph `P_Δ` for a positive fundamental discriminant `1 < Δ`,
with vertex set `ZMod Δ.natAbs` and adjacency `χ_Δ(v - u) = 1`. -/
def paleyGraph (Δ : ℤ) (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    SimpleGraph (ZMod Δ.natAbs) where
  Adj u v := fundamentalDiscriminantChar Δ hΔ (v - u) = 1
  symm := ⟨fun {u v} h ↦ (paleyDigraph_adj hΔ v u).mp
    (isSymmetric_paleyDigraph hΔ (by omega) ((paleyDigraph_adj hΔ u v).mpr h))⟩
  loopless := ⟨fun v h ↦ isLoopless_paleyDigraph hΔ hΔ1.ne' v
    ((paleyDigraph_adj hΔ v v).mpr h)⟩

/-- Definitional unfolding of `paleyGraph`. -/
lemma paleyGraph_def (Δ : ℤ) (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    paleyGraph Δ hΔ hΔ1 =
      { Adj := fun u v ↦ fundamentalDiscriminantChar Δ hΔ (v - u) = 1
        symm := ⟨fun {u v} h ↦ (paleyDigraph_adj hΔ v u).mp
          (isSymmetric_paleyDigraph hΔ (by omega)
            ((paleyDigraph_adj hΔ u v).mpr h))⟩
        loopless := ⟨fun v h ↦ isLoopless_paleyDigraph hΔ hΔ1.ne' v
          ((paleyDigraph_adj hΔ v v).mpr h)⟩ } := rfl

/-- Adjacency characterization for `paleyGraph`. -/
@[simp, grind =]
theorem paleyGraph_adj {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ)
    (u v : ZMod Δ.natAbs) :
    (paleyGraph Δ hΔ hΔ1).Adj u v ↔ fundamentalDiscriminantChar Δ hΔ (v - u) = 1 := .rfl

instance instDecidableRelPaleyGraphAdj (Δ : ℤ) (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    DecidableRel (paleyGraph Δ hΔ hΔ1).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = _))

/-- Adjacency in `paleyGraph Δ hΔ hΔ1` between integer classes via the Kronecker symbol
`(Δ / (v - u)) = 1`. -/
theorem paleyGraph_adj_intCast {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) (u v : ℤ) :
    (paleyGraph Δ hΔ hΔ1).Adj (u : ZMod Δ.natAbs) (v : ZMod Δ.natAbs) ↔
      kroneckerSym Δ (v - u) = 1 := by
  rw [paleyGraph_adj, ← Int.cast_sub, fundamentalDiscriminantChar_intCast]

/-- The bidirected digraph associated to `paleyGraph Δ hΔ hΔ1` equals `paleyDigraph Δ hΔ`. -/
@[simp]
theorem toDigraph_paleyGraph (Δ : ℤ) (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    (paleyGraph Δ hΔ hΔ1).toDigraph = paleyDigraph Δ hΔ := by
  ext u v
  simp only [toDigraph_adj, paleyGraph_adj, paleyDigraph_adj]

/-- `paleyGraph Δ hΔ hΔ1` is the circulant graph on `ZMod Δ.natAbs` with connection set
`{a | χ_Δ(a) = 1}`. -/
theorem paleyGraph_eq_circulantGraph (Δ : ℤ) (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    paleyGraph Δ hΔ hΔ1 =
      circulantGraph {a : ZMod Δ.natAbs | fundamentalDiscriminantChar Δ hΔ a = 1} := by
  ext u v
  simp only [paleyGraph_adj, circulantGraph_adj, Set.mem_ofPred_eq]
  constructor
  · intro huv
    have hne : u ≠ v := (paleyGraph Δ hΔ hΔ1).ne_of_adj huv
    exact ⟨hne, Or.inr huv⟩
  · rintro ⟨_, huv | hvu⟩
    · exact (paleyDigraph_adj hΔ _ _).mp
        (isSymmetric_paleyDigraph hΔ (by omega)
          ((paleyDigraph_adj hΔ _ _).mpr huv))
    · exact hvu

/-- The adjacency matrix of `paleyGraph Δ hΔ hΔ1` reindexed to `Fin Δ.natAbs` is the row-circulant
matrix generated by `j ↦ if χ_Δ(j) = 1 then 1 else 0`. -/
theorem adjMatrix_paleyGraph_reindex {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ)
    (R : Type*) [Zero R] [One R] :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    ((paleyGraph Δ hΔ hΔ1).adjMatrix R).reindex
        (ZMod.finEquiv Δ.natAbs).symm.toEquiv (ZMod.finEquiv Δ.natAbs).symm.toEquiv =
      Matrix.rowCirculant (fun j : Fin Δ.natAbs ↦
        if fundamentalDiscriminantChar Δ hΔ (ZMod.finEquiv Δ.natAbs j) = 1
          then (1 : R) else 0) := by
  intro _
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, adjMatrix_apply, paleyGraph_adj,
    Matrix.rowCirculant_apply]
  change (if fundamentalDiscriminantChar Δ hΔ
      (ZMod.finEquiv Δ.natAbs j - ZMod.finEquiv Δ.natAbs i) = 1 then (1 : R) else 0) = _
  rw [← map_sub]

/-- Over any field `K` of characteristic not `2`, the adjacency matrix of `paleyGraph Δ hΔ hΔ1`
reindexed to `Fin Δ.natAbs` is the row-circulant matrix generated by
`j ↦ (1 / 2) * χ_Δ(j) * (χ_Δ(j) + 1)`. -/
theorem adjMatrix_paleyGraph_reindex_of_two_ne_zero {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (hΔ1 : 1 < Δ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    ((paleyGraph Δ hΔ hΔ1).adjMatrix K).reindex
        (ZMod.finEquiv Δ.natAbs).symm.toEquiv (ZMod.finEquiv Δ.natAbs).symm.toEquiv =
      Matrix.rowCirculant (fun j : Fin Δ.natAbs ↦
        (1 / 2 : K) * (fundamentalDiscriminantChar Δ hΔ (ZMod.finEquiv Δ.natAbs j) : K) *
          ((fundamentalDiscriminantChar Δ hΔ (ZMod.finEquiv Δ.natAbs j) : K) + 1)) := by
  intro _
  have hdiag : (paleyGraph Δ hΔ hΔ1).adjMatrix K = (paleyDigraph Δ hΔ).adjMatrix K := by
    ext u v
    simp only [adjMatrix_apply, Digraph.adjMatrix_apply, paleyGraph_adj, paleyDigraph_adj]
  rw [hdiag, adjMatrix_paleyDigraph_reindex_of_two_ne_zero hΔ h2]

/-- Over `ℂ`, the adjacency matrix of `paleyGraph Δ hΔ hΔ1` reindexed to `Fin Δ.natAbs` is the
row-circulant matrix generated by `j ↦ (1 / 2) * χ_Δ(j) * (χ_Δ(j) + 1)`. -/
theorem adjMatrix_paleyGraph_reindex_complex {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (hΔ1 : 1 < Δ) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    ((paleyGraph Δ hΔ hΔ1).adjMatrix ℂ).reindex
        (ZMod.finEquiv Δ.natAbs).symm.toEquiv (ZMod.finEquiv Δ.natAbs).symm.toEquiv =
      Matrix.rowCirculant (fun j : Fin Δ.natAbs ↦
        (1 / 2 : ℂ) * (fundamentalDiscriminantChar Δ hΔ (ZMod.finEquiv Δ.natAbs j) : ℂ) *
          ((fundamentalDiscriminantChar Δ hΔ (ZMod.finEquiv Δ.natAbs j) : ℂ) + 1)) :=
  adjMatrix_paleyGraph_reindex_of_two_ne_zero hΔ hΔ1 (by norm_num)

/-- For every positive fundamental discriminant `1 < Δ`, the generalized Paley graph
`paleyGraph Δ hΔ hΔ1` is regular of degree `Δ.natAbs.totient / 2`. -/
theorem isRegularOfDegree_paleyGraph {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    (paleyGraph Δ hΔ hΔ1).IsRegularOfDegree (Δ.natAbs.totient / 2) := by
  intro _ v
  have hreg := (isRegularOfDegree_paleyDigraph hΔ hΔ1.ne' v).1
  rw [Digraph.outDegree_eq_card_filter] at hreg
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  simpa only [paleyGraph_adj, paleyDigraph_adj] using hreg

end PaleyGraph

section CycleCharacterization

private lemma paleyGraph_iso_cycleGraph_of_char_eq_one_iff {Δ : ℤ}
    (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) (h2 : 2 ≤ Δ.natAbs)
    (hiff : ∀ a : ZMod Δ.natAbs, fundamentalDiscriminantChar Δ hΔ a = 1 ↔ a = 1 ∨ a = -1) :
    Nonempty (paleyGraph Δ hΔ hΔ1 ≃g cycleGraph Δ.natAbs) := by
  have : NeZero Δ.natAbs := hΔ.neZero_natAbs
  have h1 : (1 : Fin Δ.natAbs).val = 1 := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < Δ.natAbs)]
  have hcyc_iff : ∀ i j : Fin Δ.natAbs,
      (cycleGraph Δ.natAbs).Adj i j ↔ i - j = 1 ∨ j - i = 1 := by
    intro i j
    rw [cycleGraph_adj', Fin.ext_iff, Fin.ext_iff, h1]
  refine ⟨⟨(ZMod.finEquiv Δ.natAbs).symm.toEquiv, ?_⟩⟩
  intro u v
  rw [hcyc_iff, paleyGraph_adj, hiff]
  have h1z : ∀ z : ZMod Δ.natAbs, (ZMod.finEquiv Δ.natAbs).symm z = 1 ↔ z = 1 := fun z ↦ by
    rw [← map_one (ZMod.finEquiv Δ.natAbs).symm, EmbeddingLike.apply_eq_iff_eq]
  change ((ZMod.finEquiv Δ.natAbs).symm u - (ZMod.finEquiv Δ.natAbs).symm v = 1 ∨
      (ZMod.finEquiv Δ.natAbs).symm v - (ZMod.finEquiv Δ.natAbs).symm u = 1) ↔
    v - u = 1 ∨ v - u = -1
  rw [← map_sub, ← map_sub, h1z, h1z, or_comm]
  exact or_congr Iff.rfl (by constructor <;> intro h <;> linear_combination -h)

private lemma char_five_eq_one_iff (h5 : Int.IsFundamentalDiscr 5) (a : ZMod 5) :
    fundamentalDiscriminantChar 5 h5 a = 1 ↔ a = 1 ∨ a = -1 := by
  have hval : ∀ n : ℕ, fundamentalDiscriminantChar 5 h5 (n : ZMod 5) = jacobiSym n 5 := fun n ↦ by
    rw [← Int.cast_natCast, fundamentalDiscriminantChar_intCast,
      kroneckerSym_eq_jacobiSym_natAbs (by decide)]
    rfl
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < 5 ∧ a = k := ⟨a.val, a.val_lt, (ZMod.natCast_zmod_val a).symm⟩
  interval_cases k
  · have h0 : fundamentalDiscriminantChar 5 h5 (0 : ZMod 5) = 0 := by
      rw [← Nat.cast_zero, hval]; norm_num
    rw [Nat.cast_zero, h0]; decide
  · have h1 : fundamentalDiscriminantChar 5 h5 (1 : ZMod 5) = 1 := by
      rw [← Nat.cast_one, hval]; norm_num
    rw [Nat.cast_one, h1]; decide
  · have h2 : fundamentalDiscriminantChar 5 h5 ((2 : ℕ) : ZMod 5) = -1 := by
      rw [hval]; norm_num
    rw [h2]; decide
  · have h3 : fundamentalDiscriminantChar 5 h5 ((3 : ℕ) : ZMod 5) = -1 := by
      rw [hval]; norm_num
    rw [h3]; decide
  · have h4 : fundamentalDiscriminantChar 5 h5 ((4 : ℕ) : ZMod 5) = 1 := by
      rw [hval]; norm_num
    rw [h4]; decide

private lemma char_eight_eq_one_iff (h8 : Int.IsFundamentalDiscr 8) (a : ZMod 8) :
    fundamentalDiscriminantChar 8 h8 a = 1 ↔ a = 1 ∨ a = -1 := by
  have hval : ∀ n : ℕ, fundamentalDiscriminantChar 8 h8 (n : ZMod 8) = ZMod.χ₈ (n : ZMod 8) :=
    fun n ↦ by simpa only [Int.cast_natCast] using fundamentalDiscriminantChar_eight (n : ℤ)
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < 8 ∧ a = k := ⟨a.val, a.val_lt, (ZMod.natCast_zmod_val a).symm⟩
  interval_cases k <;> rw [hval] <;> decide

private lemma char_twelve_eq_one_iff (h12 : Int.IsFundamentalDiscr 12) (a : ZMod 12) :
    fundamentalDiscriminantChar 12 h12 a = 1 ↔ a = 1 ∨ a = -1 := by
  have hodd : ∀ n : ℕ, Odd n →
      fundamentalDiscriminantChar 12 h12 (n : ZMod 12) = jacobiSym 12 n := fun n hn ↦ by
    simpa only [Int.cast_natCast] using fundamentalDiscriminantChar_natCast_eq_jacobiSym h12 hn
  have hnonunit : ∀ x : ZMod 12, ¬ IsUnit x → fundamentalDiscriminantChar 12 h12 x = 0 :=
    fun x hx ↦ MulChar.map_nonunit _ hx
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < 12 ∧ a = k :=
    ⟨a.val, a.val_lt, (ZMod.natCast_zmod_val a).symm⟩
  interval_cases k
  · rw [hnonunit _ (by decide)]; decide
  · have h1 : fundamentalDiscriminantChar 12 h12 ((1 : ℕ) : ZMod 12) = 1 := by
      rw [hodd 1 (by decide)]; norm_num
    rw [h1]; decide
  · rw [hnonunit _ (by decide)]; decide
  · rw [hnonunit _ (by decide)]; decide
  · rw [hnonunit _ (by decide)]; decide
  · have h5 : fundamentalDiscriminantChar 12 h12 ((5 : ℕ) : ZMod 12) = -1 := by
      rw [hodd 5 (by decide)]; norm_num
    rw [h5]; decide
  · rw [hnonunit _ (by decide)]; decide
  · have h7 : fundamentalDiscriminantChar 12 h12 ((7 : ℕ) : ZMod 12) = -1 := by
      rw [hodd 7 (by decide)]; norm_num
    rw [h7]; decide
  · rw [hnonunit _ (by decide)]; decide
  · rw [hnonunit _ (by decide)]; decide
  · rw [hnonunit _ (by decide)]; decide
  · have h11 : fundamentalDiscriminantChar 12 h12 ((11 : ℕ) : ZMod 12) = 1 := by
      rw [hodd 11 (by decide)]; norm_num
    rw [h11]; decide

/-- For `1 < Δ`, `paleyGraph Δ hΔ hΔ1` is isomorphic to `cycleGraph m` for some `m ≥ 3` if and
only if `Δ = 5`, `Δ = 8`, or `Δ = 12`. -/
theorem exists_ge_three_paleyGraph_iso_cycleGraph_iff {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (hΔ1 : 1 < Δ) :
    (∃ m ≥ 3, Nonempty (paleyGraph Δ hΔ hΔ1 ≃g cycleGraph m)) ↔
      Δ = 5 ∨ Δ = 8 ∨ Δ = 12 := by
  have : NeZero Δ.natAbs := hΔ.neZero_natAbs
  constructor
  · rintro ⟨m, hm3, ⟨φ⟩⟩
    have hm_eq : Δ.natAbs = m := by
      have hcard := Fintype.card_congr φ.toEquiv
      simpa only [ZMod.card, Fintype.card_fin] using hcard
    have hdeg_cyc : (cycleGraph m).degree (φ 0) = 2 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      exact cycleGraph_degree_three_le
    have hdeg_paley : (paleyGraph Δ hΔ hΔ1).degree 0 = Δ.natAbs.totient / 2 :=
      isRegularOfDegree_paleyGraph hΔ hΔ1 0
    have hdeg_eq : Δ.natAbs.totient / 2 = 2 := by
      rw [← hdeg_paley, ← φ.degree_eq 0, hdeg_cyc]
    have heven : Even Δ.natAbs.totient :=
      even_totient_natAbs_of_isFundamentalDiscr_of_ne_one hΔ hΔ1.ne'
    have htot4 : Δ.natAbs.totient = 4 := by
      obtain ⟨t, ht⟩ := even_iff_two_dvd.mp heven
      omega
    have hcases := totient_eq_four_iff.mp htot4
    have hΔ_eq : (Δ.natAbs : ℤ) = Δ := Int.natAbs_of_nonneg (by omega)
    rcases hcases with h5 | h8 | h10 | h12
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · have h10' : Δ = 10 := by omega
      have hmod := hΔ.emod_four_eq_zero_or_one
      omega
    · exact Or.inr (Or.inr (by omega))
  · intro hcases
    refine ⟨Δ.natAbs, by omega, ?_⟩
    rcases hcases with rfl | rfl | rfl
    · exact paleyGraph_iso_cycleGraph_of_char_eq_one_iff hΔ hΔ1 (by decide)
        (char_five_eq_one_iff hΔ)
    · exact paleyGraph_iso_cycleGraph_of_char_eq_one_iff hΔ hΔ1 (by decide)
        (char_eight_eq_one_iff hΔ)
    · exact paleyGraph_iso_cycleGraph_of_char_eq_one_iff hΔ hΔ1 (by decide)
        (char_twelve_eq_one_iff hΔ)

/-- For `1 < Δ`, `paleyGraph Δ hΔ hΔ1` is isomorphic to `cycleGraph Δ.natAbs` if and only if
`Δ = 5`, `Δ = 8`, or `Δ = 12`. -/
theorem paleyGraph_iso_cycleGraph_iff {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    Nonempty (paleyGraph Δ hΔ hΔ1 ≃g cycleGraph Δ.natAbs) ↔ Δ = 5 ∨ Δ = 8 ∨ Δ = 12 := by
  have h5 := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  constructor
  · intro h
    exact (exists_ge_three_paleyGraph_iso_cycleGraph_iff hΔ hΔ1).mp ⟨Δ.natAbs, by omega, h⟩
  · intro hcases
    obtain ⟨m, hm3, ⟨φ⟩⟩ := (exists_ge_three_paleyGraph_iso_cycleGraph_iff hΔ hΔ1).mpr hcases
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    have hm_eq : m = Δ.natAbs := by
      have hcard := Fintype.card_congr φ.toEquiv
      simpa only [ZMod.card, Fintype.card_fin] using hcard.symm
    subst hm_eq
    exact ⟨φ⟩

end CycleCharacterization

section Witnesses

/-- `12` is a fundamental discriminant (`12 = 4 * 3` with `3` squarefree and `3 ≡ 3 (mod 4)`). -/
theorem isFundamentalDiscr_twelve : Int.IsFundamentalDiscr 12 := by
  rw [show (12 : ℤ) = 4 * 3 by norm_num, Int.isFundamentalDiscr_four_mul]
  exact ⟨Int.squarefree_natAbs.mp (by norm_num : Nat.Prime 3).squarefree, Or.inr (by norm_num)⟩

/-- `21` is a fundamental discriminant (`21 ≡ 1 (mod 4)` and `21 = 3 * 7` is squarefree). -/
theorem isFundamentalDiscr_twentyOne : Int.IsFundamentalDiscr 21 := by
  refine Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨by norm_num, ?_⟩)
  rw [← Int.squarefree_natAbs]
  have h37 : IsRelPrime (3 : ℕ) 7 := fun d hd3 hd7 ↦ by
    have h := Nat.dvd_gcd hd3 hd7
    norm_num at h
    simp [h]
  have hsf : Squarefree (3 * 7 : ℕ) := squarefree_mul_iff.mpr
    ⟨h37, (by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩
  simpa using hsf

/-- `-3` is a fundamental discriminant (`-3 ≡ 1 (mod 4)` and squarefree). -/
theorem isFundamentalDiscr_neg_three : Int.IsFundamentalDiscr (-3) := by
  refine Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨by norm_num, ?_⟩)
  exact Int.squarefree_natAbs.mp (by norm_num : Nat.Prime 3).squarefree

/-- `P_{12}` is regular of degree `2`. -/
theorem paleyGraph_twelve_isRegularOfDegree :
    (paleyGraph 12 isFundamentalDiscr_twelve (by norm_num)).IsRegularOfDegree 2 := by
  have hreg := isRegularOfDegree_paleyGraph isFundamentalDiscr_twelve (by norm_num)
  rw [show (12 : ℤ).natAbs.totient / 2 = 2 by decide] at hreg
  intro v
  convert hreg v

/-- `P_{21}` is regular of degree `6`. -/
theorem paleyGraph_twentyOne_isRegularOfDegree :
    (paleyGraph 21 isFundamentalDiscr_twentyOne (by norm_num)).IsRegularOfDegree 6 := by
  have hreg := isRegularOfDegree_paleyGraph isFundamentalDiscr_twentyOne (by norm_num)
  rw [show (21 : ℤ).natAbs.totient / 2 = 6 by decide] at hreg
  intro v
  convert hreg v

/-- Explicit adjacency and non-adjacency witnesses in `P_{12}`: `0` is adjacent to `1` and `11`,
and not adjacent to `5`. -/
theorem paleyGraph_twelve_adj_witnesses :
    (paleyGraph 12 isFundamentalDiscr_twelve (by norm_num)).Adj 0 1 ∧
      (paleyGraph 12 isFundamentalDiscr_twelve (by norm_num)).Adj 0 11 ∧
      ¬ (paleyGraph 12 isFundamentalDiscr_twelve (by norm_num)).Adj 0 5 := by
  have hodd : ∀ n : ℕ, Odd n →
      fundamentalDiscriminantChar 12 isFundamentalDiscr_twelve
        (n : ZMod 12) = jacobiSym 12 n := fun n hn ↦ by
    simpa only [Int.cast_natCast] using
      fundamentalDiscriminantChar_natCast_eq_jacobiSym isFundamentalDiscr_twelve hn
  simp only [paleyGraph_adj, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (1 : ZMod 12) = ((1 : ℕ) : ZMod 12) from rfl, hodd 1 (by decide)]; norm_num
  · rw [show (11 : ZMod 12) = ((11 : ℕ) : ZMod 12) from rfl, hodd 11 (by decide)]; norm_num
  · rw [show (5 : ZMod 12) = ((5 : ℕ) : ZMod 12) from rfl, hodd 5 (by decide)]; norm_num

/-- Explicit adjacency and non-adjacency witnesses in `P_{21}`: `0` is adjacent to `1`, `4`, and
`5`, and not adjacent to `2` or `3`. -/
theorem paleyGraph_twentyOne_adj_witnesses :
    (paleyGraph 21 isFundamentalDiscr_twentyOne (by norm_num)).Adj 0 1 ∧
      (paleyGraph 21 isFundamentalDiscr_twentyOne (by norm_num)).Adj 0 4 ∧
      (paleyGraph 21 isFundamentalDiscr_twentyOne (by norm_num)).Adj 0 5 ∧
      ¬ (paleyGraph 21 isFundamentalDiscr_twentyOne (by norm_num)).Adj 0 2 ∧
      ¬ (paleyGraph 21 isFundamentalDiscr_twentyOne (by norm_num)).Adj 0 3 := by
  have hval : ∀ n : ℤ,
      fundamentalDiscriminantChar 21 isFundamentalDiscr_twentyOne
        (n : ZMod 21) = jacobiSym n 21 := fun n ↦ by
    rw [fundamentalDiscriminantChar_intCast, kroneckerSym_eq_jacobiSym_natAbs (by decide)]
    rfl
  simp only [paleyGraph_adj, sub_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← Int.cast_one, hval]; norm_num
  · rw [show (4 : ZMod 21) = ((4 : ℤ) : ZMod 21) from rfl, hval]; norm_num
  · rw [show (5 : ZMod 21) = ((5 : ℤ) : ZMod 21) from rfl, hval]; norm_num
  · rw [show (2 : ZMod 21) = ((2 : ℤ) : ZMod 21) from rfl, hval]; norm_num
  · rw [show (3 : ZMod 21) = ((3 : ℤ) : ZMod 21) from rfl, hval]; norm_num

/-- Concrete witness that `P_{12}` is isomorphic to `cycleGraph 12`. -/
theorem paleyGraph_twelve_iso_cycleGraph :
    Nonempty (paleyGraph 12 isFundamentalDiscr_twelve (by norm_num) ≃g cycleGraph 12) :=
  (paleyGraph_iso_cycleGraph_iff isFundamentalDiscr_twelve (by norm_num)).mpr
    (Or.inr (Or.inr rfl))

/-- Concrete witness that `P_{21}` is not isomorphic to `cycleGraph 21` (nor to any `cycleGraph m`
with `m ≥ 3`). -/
theorem paleyGraph_twentyOne_not_iso_cycleGraph :
    ¬ Nonempty (paleyGraph 21 isFundamentalDiscr_twentyOne (by norm_num) ≃g cycleGraph 21) ∧
      ¬ ∃ m ≥ 3, Nonempty
        (paleyGraph 21 isFundamentalDiscr_twentyOne (by norm_num) ≃g cycleGraph m) :=
  ⟨fun h ↦ by
    have hc := (paleyGraph_iso_cycleGraph_iff isFundamentalDiscr_twentyOne (by norm_num)).mp h
    omega,
   fun h ↦ by
    have hc := (exists_ge_three_paleyGraph_iso_cycleGraph_iff
      isFundamentalDiscr_twentyOne (by norm_num)).mp h
    omega⟩

/-- Concrete directed witness: `P_{-3}` is oriented, loopless, 1-regular, and not symmetric. -/
theorem paleyDigraph_neg_three_witness :
    have : NeZero (-3 : ℤ).natAbs := isFundamentalDiscr_neg_three.neZero_natAbs
    let D := paleyDigraph (-3) isFundamentalDiscr_neg_three
    D.IsOriented ∧ D.IsLoopless ∧ D.IsRegularOfDegree 1 ∧ ¬ D.IsSymmetric := by
  intro _
  have hval : ∀ n : ℤ,
      fundamentalDiscriminantChar (-3) isFundamentalDiscr_neg_three
        (n : ZMod 3) = jacobiSym n 3 := fun n ↦ by
    rw [fundamentalDiscriminantChar_intCast, kroneckerSym_eq_jacobiSym_natAbs (by decide)]
    rfl
  have hreg := isRegularOfDegree_paleyDigraph isFundamentalDiscr_neg_three (by norm_num)
  rw [show (-3 : ℤ).natAbs.totient / 2 = 1 by decide] at hreg
  refine ⟨isOriented_paleyDigraph isFundamentalDiscr_neg_three (by norm_num),
    isLoopless_paleyDigraph isFundamentalDiscr_neg_three (by norm_num),
    hreg, fun hsymm ↦ ?_⟩
  have hadj : (paleyDigraph (-3) isFundamentalDiscr_neg_three).Adj 0 1 := by
    rw [paleyDigraph_adj, sub_zero, ← Int.cast_one, hval]
    norm_num
  have hrev : (paleyDigraph (-3) isFundamentalDiscr_neg_three).Adj 1 0 := hsymm hadj
  rw [paleyDigraph_adj, zero_sub, ← Int.cast_one, ← Int.cast_neg, hval] at hrev
  norm_num at hrev

end Witnesses

end Papers.arxiv_2212_02005
