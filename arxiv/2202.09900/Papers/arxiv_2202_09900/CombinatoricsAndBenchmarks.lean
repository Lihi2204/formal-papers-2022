module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger, "A
   Linear Time, and Constant Space, Algorithm to Compute the Mixed Moments of the Multivariate
   Normal Distributions", arXiv:2202.09900, https://arxiv.org/abs/2202.09900. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2202_09900.TrivariateAlgorithm

import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# General `k`-Variate Algorithm `MOMd` and Enumerative Combinatorics (`arXiv:2202.09900`)

Formalizes the general `k`-variate recursive moment algorithm `MOMd` (`O(M^k)` state
space, `main.tex` lines 95–118), the generic 4-variate `(3, 3, 3, 3)` symbolic covariance matrix
(`main.tex` lines 102–115), the `MOM3` vs `MOMd` agreement checks at `(10, 10, 10)` and
`(570, 560, 750)` (`main.tex` lines 142–157), the `k`-gender marriage / pair-partition enumerative
bijection (`main.tex` lines 48–51, 168–190), the closed-form trivariate marriage count formula,
and the trivariate `(20, 20, 20)` marriage benchmark at `(a₁₂, a₁₃, a₂₃) = (9, 7, 5)` equal to
`444975998773143505634352562176000000000` (`main.tex` lines 192–200).

## Main declarations

- `Papers.arxiv_2202_09900.momd`, `Papers.arxiv_2202_09900.momd_eq_symMixedMoment`, and
  `Papers.arxiv_2202_09900.momd_eq_mixedMoment`: general `k`-variate algorithm `MOMd` and
  exactness theorems.
- `Papers.arxiv_2202_09900.genericFourCovMatrix` and
  `Papers.arxiv_2202_09900.momd_genericFourCovMatrix_three`: generic 4-variate `(3, 3, 3, 3)`
  symbolic moment.
- `Papers.arxiv_2202_09900.mom3Sym_ten_eq_momd` and
  `Papers.arxiv_2202_09900.mom3_paper_example_eq_momd`: `MOM3` vs `MOMd` agreement checks.
- `Papers.arxiv_2202_09900.card_genderPair`,
  `Papers.arxiv_2202_09900.crossGenderMarriageCount`,
  `Papers.arxiv_2202_09900.sameGenderMarriageCount`,
  `Papers.arxiv_2202_09900.marriage_count_sum_eq_parts_card`, and
  `Papers.arxiv_2202_09900.coeff_symMixedMoment_eq_card_marriages`: general `k`-gender marriage
  enumeration and wedding-count conservation.
- `Papers.arxiv_2202_09900.coeff_bivarMatrix_eq_card_marriages` and
  `Papers.arxiv_2202_09900.coeff_mom2_three_hundred_two_hundred`: bivariate marriage enumeration
  and the `(300, 200)` / `100` benchmark (`main.tex` lines 171–172, 186–190).
- `Papers.arxiv_2202_09900.coeff_triMatrix_eq_card_marriages`,
  `Papers.arxiv_2202_09900.coeff_tri_symMixedMoment_formula`,
  `Papers.arxiv_2202_09900.trivariate_twenty_marriage_count`, and
  `Papers.arxiv_2202_09900.trivariate_twenty_marriage_card`: trivariate marriage bijection,
  closed-form formula, and `(20, 20, 20)` / `(9, 7, 5)` benchmark.
- `Papers.arxiv_2202_09900.trivariate_twenty_marriage_typo_ne`: counterexample witnessing the
  `c₁₃^{a₂₃}` exponent typo in `main.tex` line 174 (`README.md#formalization-notes`).

## Source correspondence

- `main.tex`: lines 48–51, 95–118 (`MOMd`, generic 4D `(3,3,3,3)`),
  142–157 (`MOM3` vs `MOMd`), and 168–200 (`k`-gender marriage combinatorics, bivariate `(300,200)`,
  and trivariate `(20,20,20)` / `(9,7,5)` calculation).

## Formalization Notes

- `main.tex:174`: middle exponent written `c_{13}^{a_{23}}` in display formula; formalized with
  `a_{13}` matching lines 182–183 (`a_{13}` `{S1, S3}` marriages), with counterexample
  `trivariate_twenty_marriage_typo_ne` (`README.md#formalization-notes`).
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators Nat

namespace Papers.arxiv_2202_09900

/-! ### 1. General `k`-Variate Algorithm `MOMd` -/

/-- Fuel-indexed recursive implementation of `MOMd` via Stein's mixed recurrence. -/
def momdAux {R : Type*} [CommRing R] {k : ℕ} (C : Matrix (Fin k) (Fin k) R) :
    ℕ → (Fin k → ℕ) → R
  | 0, _ => 1
  | N + 1, m =>
    match (Finset.univ.filter fun i : Fin k ↦ m i ≠ 0).min with
    | ⊤ => 1
    | (i₀ : Fin k) =>
      let m' : Fin k → ℕ := Function.update m i₀ (m i₀ - 1)
      ∑ j : Fin k, C i₀ j * (m' j : R) *
        (if m' j = 0 then 0 else momdAux C N (Function.update m' j (m' j - 1)))

/-- **General `k`-Variate Moment Algorithm (`MOMd`)**:
computes `M_C(m₁, ..., m_k)` for any symmetric `k × k` matrix `C` over a commutative ring `R`
on the `∏ i, (m_i + 1) ≤ (M + 1)^k` multi-index lattice. -/
def momd {R : Type*} [CommRing R] {k : ℕ} (C : Matrix (Fin k) (Fin k) R) (m : Fin k → ℕ) : R :=
  momdAux C (∑ i : Fin k, m i) m

private lemma momdAux_spec {R : Type*} [CommRing R] {k : ℕ}
    {C : Matrix (Fin k) (Fin k) R} (hCsym : C.IsSymm) (N : ℕ) :
    ∀ m : Fin k → ℕ, (∑ i : Fin k, m i) ≤ N → momdAux C N m = symMixedMoment C m := by
  induction N with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by
      ext i
      have hle : m i ≤ ∑ j : Fin k, m j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have h0i : (0 : Fin k → ℕ) i = 0 := rfl
      omega
    subst hm0
    simp [momdAux]
  | succ N ih =>
    intro m hm
    dsimp only [momdAux]
    cases hmin : (Finset.univ.filter fun i : Fin k ↦ m i ≠ 0).min with
    | top =>
      have hemp : (Finset.univ.filter fun i : Fin k ↦ m i ≠ 0) = ∅ :=
        Finset.min_eq_top.mp hmin
      have hm0 : m = 0 := by
        ext i
        by_contra hne
        have hmem : i ∈ Finset.univ.filter fun j : Fin k ↦ m j ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty i hmem
      subst hm0
      simp
    | coe i₀ =>
      have hi₀_mem : i₀ ∈ Finset.univ.filter fun i : Fin k ↦ m i ≠ 0 :=
        Finset.mem_of_min hmin
      have hi₀ : m i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
      let m' : Fin k → ℕ := Function.update m i₀ (m i₀ - 1)
      have hm_eq : Function.update m' i₀ (m' i₀ + 1) = m := by
        ext i
        by_cases hi : i = i₀
        · subst hi
          simp only [m', Function.update_self]
          omega
        · simp [m', hi]
      have hsum_m' : (∑ i : Fin k, m' i) + 1 = ∑ i : Fin k, m i := by
        rw [← Finset.add_sum_erase Finset.univ m' (Finset.mem_univ i₀),
          ← Finset.add_sum_erase Finset.univ m (Finset.mem_univ i₀)]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, m' i = ∑ i ∈ Finset.univ.erase i₀, m i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [m', Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [hrest]
        simp only [m', Function.update_self]
        omega
      rw [← hm_eq, symMixedMoment_mixed_recurrence hCsym m' i₀]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : m' j = 0
      · simp [hj]
      · have hm'_eq : Function.update (Function.update m' i₀ (m' i₀ + 1)) i₀
            (Function.update m' i₀ (m' i₀ + 1) i₀ - 1) = m' := by
          simp [Function.update_self]
        simp only [m', hm'_eq, hj, ↓reduceIte]
        congr 1
        refine ih (Function.update m' j (m' j - 1)) ?_
        have hsum_j :
            (∑ i : Fin k, Function.update m' j (m' j - 1) i) + 1 = ∑ i : Fin k, m' i := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase Finset.univ m' (Finset.mem_univ j)]
          have hrest : ∑ i ∈ Finset.univ.erase j, Function.update m' j (m' j - 1) i =
              ∑ i ∈ Finset.univ.erase j, m' i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp only [Function.update_of_ne (Finset.mem_erase.mp hi).1]
          rw [hrest, Function.update_self]
          omega
        change (∑ i : Fin k, Function.update m' j (m' j - 1) i) ≤ N
        omega

/-- Exactness of `momd` for `symMixedMoment C m` for any symmetric matrix `C`. -/
theorem momd_eq_symMixedMoment {R : Type*} [CommRing R] {k : ℕ}
    {C : Matrix (Fin k) (Fin k) R} (hCsym : C.IsSymm) (m : Fin k → ℕ) :
    momd C m = symMixedMoment C m :=
  momdAux_spec hCsym (∑ i : Fin k, m i) m le_rfl

/-- Exactness of `momd` for the analytic multivariate normal mixed moment `mixedMoment C m`
whenever `C.PosSemidef`. -/
theorem momd_eq_mixedMoment {k : ℕ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hpsd : C.PosSemidef) (m : Fin k → ℕ) :
    momd C m = mixedMoment C m := by
  rw [momd_eq_symMixedMoment hpsd.1.isSymm m, ← mixedMoment_eq_symMixedMoment hpsd]

/-! ### 2. Generic Four-Variate `(3, 3, 3, 3)` Symbolic Covariance Matrix -/

/-- Generic `4 × 4` symbolic correlation matrix
`[[1, c₁₂, c₁₃, c₁₄], [c₁₂, 1, c₂₃, c₂₄], [c₁₃, c₂₃, 1, c₃₄], [c₁₄, c₂₄, c₃₄, 1]]`
(`main.tex` lines 105–111). -/
noncomputable def genericFourCovMatrix :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 6) ℚ) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 1
    | 0, 1 | 1, 0 => MvPolynomial.X 0
    | 0, 2 | 2, 0 => MvPolynomial.X 1
    | 0, 3 | 3, 0 => MvPolynomial.X 2
    | 1, 2 | 2, 1 => MvPolynomial.X 3
    | 1, 3 | 3, 1 => MvPolynomial.X 4
    | 2, 3 | 3, 2 => MvPolynomial.X 5

lemma genericFourCovMatrix_isSymm : genericFourCovMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Generic four-variate `(3, 3, 3, 3)` symbolic moment computed via `momd`
(`main.tex` line 114). -/
theorem momd_genericFourCovMatrix_three :
    momd genericFourCovMatrix ![3, 3, 3, 3] =
      symMixedMoment genericFourCovMatrix ![3, 3, 3, 3] :=
  momd_eq_symMixedMoment genericFourCovMatrix_isSymm ![3, 3, 3, 3]

/-- Specializing all six correlation parameters of `momd genericFourCovMatrix ![3, 3, 3, 3]` to `1`
recovers `11‼ = 10395`. -/
theorem eval_ones_momd_genericFourCovMatrix_three :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun _ : Fin 6 ↦ (1 : ℝ))
        (momd genericFourCovMatrix ![3, 3, 3, 3]) =
      10395 := by
  rw [momd_genericFourCovMatrix_three, ← MvPolynomial.coe_eval₂Hom, map_symMixedMoment]
  have hmat : genericFourCovMatrix.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) (fun _ ↦ 1)) =
      Matrix.of fun _ _ : Fin 4 ↦ (1 : ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [genericFourCovMatrix]
  have hm : (![3, 3, 3, 3] : Fin 4 → ℕ) = fun _ : Fin 4 ↦ 3 := by
    ext i; fin_cases i <;> rfl
  rw [hmat, hm]
  exact symMixedMoment_fin4_three_all_ones

/-- Universal agreement between symbolic `MOM3(c12, c13, c23, [m1, m2, m3])` and
`MOMd([[1, c12, c13], [c12, 1, c23], [c13, c23, 1]], [m1, m2, m3])` (`main.tex` lines 140–147). -/
theorem mom3Sym_eq_momd (m₁ m₂ m₃ : ℕ) :
    mom3Sym m₁ m₂ m₃ =
      algebraMap (MvPolynomial (Fin 3) ℚ) TriSymField
        (momd (triMatrix (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2))
          ![m₁, m₂, m₃]) := by
  rw [mom3Sym_eq_symMixedMoment, momd_eq_symMixedMoment (triMatrix_isSymm _ _ _)]

/-- Symbolic `(10, 10, 10)` check (`main.tex` lines 142–146):
`MOM3(c12, c13, c23, [10, 10, 10]) = MOMd([[1,c12,c13],[c12,1,c23],[c13,c23,1]], [10,10,10])`. -/
theorem mom3Sym_ten_eq_momd :
    mom3Sym 10 10 10 =
      algebraMap (MvPolynomial (Fin 3) ℚ) TriSymField
        (momd (triMatrix (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2))
          ![10, 10, 10]) :=
  mom3Sym_eq_momd 10 10 10

/-- Numerical benchmark agreement `lu1 = lu2` (`main.tex` lines 151–157):
`MOM3(1/2, 1/3, 1/4, [570, 560, 750])` equals
`MOMd([[1, 1/2, 1/3], [1/2, 1, 1/4], [1/3, 1/4, 1]], [570, 560, 750])`. -/
theorem mom3_paper_example_eq_momd :
    mom3 (1 / 2 : ℚ) (1 / 3) (1 / 4) 570 560 750 =
      momd (triMatrix (1 / 2 : ℚ) (1 / 3) (1 / 4)) ![570, 560, 750] := by
  rw [mom3_paper_example_eq_symMixedMoment, momd_eq_symMixedMoment (triMatrix_isSymm _ _ _)]

/-! ### 3. `k`-Gender Marriage Enumeration via Symbolic Pair Partitions -/

/-- Ordered pair of distinct genders `(i, j)` with `i < j` in a `k`-gender society. -/
abbrev GenderPair (k : ℕ) := { p : Fin k × Fin k // p.1 < p.2 }

/-- In a `k`-gender society, there are `k * (k - 1) / 2` distinct heterosexual marriage gender
types (`main.tex` line 50). -/
theorem card_genderPair (k : ℕ) : Fintype.card (GenderPair k) = k * (k - 1) / 2 := by
  rw [← Finset.card_univ]
  have hbij : (Finset.univ : Finset (GenderPair k)).card =
      ((Finset.univ : Finset (Fin k)).powersetCard 2).card := by
    refine Finset.card_bij (fun e _ ↦ ({e.1.1, e.1.2} : Finset (Fin k))) ?_ ?_ ?_
    · intro e _
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt e.2)⟩
    · intro e₁ _ e₂ _ heq
      have h1_mem : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin k)) := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      have h2_mem : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin k)) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1_mem h2_mem
      have he1 := e₁.2
      have he2 := e₂.2
      rcases h1_mem with h1 | h1 <;> rcases h2_mem with h2 | h2
      · omega
      · exact Subtype.ext (Prod.ext h1 h2)
      · omega
      · omega
    · intro s hs
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact ⟨⟨(x, y), hlt⟩, Finset.mem_univ _, rfl⟩
      · exact (hxy rfl).elim
      · exact ⟨⟨(y, x), hgt⟩, Finset.mem_univ _, Finset.pair_comm y x⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_fin, Nat.choose_two_right]

/-- Generic symbolic `k × k` correlation matrix over `ℕ[c_{ij} : i < j]` with diagonal `1`
(weight `1` for same-sex marriages) and `(i, j)` entry `c_{min(i,j), max(i,j)}` (weight `c_{ij}` for
heterosexual `{S_i, S_j}` marriages). -/
noncomputable def symCorrMatrix (k : ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (GenderPair k) ℕ) :=
  Matrix.of fun i j ↦
    if h : i = j then 1
    else if hij : i < j then MvPolynomial.X ⟨(i, j), hij⟩
    else MvPolynomial.X ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm h)⟩

private lemma symCorrMatrix_isSymm (k : ℕ) : (symCorrMatrix k).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symCorrMatrix, Matrix.of_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hne : j ≠ i := ne_of_gt hlt
    have hnot : ¬ j < i := not_lt_of_gt hlt
    simp [ne_of_lt hlt, hlt, hne, hnot]
  · simp
  · have hne : j ≠ i := ne_of_lt hgt
    have hnot : ¬ i < j := not_lt_of_gt hgt
    simp [ne_of_gt hgt, hgt, hne, hnot]

/-- Number of heterosexual marriages of gender type `e = (i, j)` (`i < j`) in a marriage
partition `P` of `MomIdx m = Σ r, Fin (m r)`. -/
noncomputable def crossGenderMarriageCount {k : ℕ} {m : Fin k → ℕ}
    (P : Finpartition (Finset.univ : Finset (MomIdx m))) (e : GenderPair k) : ℕ :=
  (P.parts.filter fun B ↦ ∃ x ∈ B, ∃ y ∈ B, x.1 = e.1.1 ∧ y.1 = e.1.2).card

private noncomputable def blockGenderExponent {k : ℕ} {m : Fin k → ℕ}
    (B : Finset (MomIdx m)) : GenderPair k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun e : GenderPair k ↦
    if ∃ x ∈ B, ∃ y ∈ B, x.1 = e.1.1 ∧ y.1 = e.1.2 then 1 else 0

private lemma blockGenderExponent_apply {k : ℕ} {m : Fin k → ℕ}
    (B : Finset (MomIdx m)) (e : GenderPair k) :
    blockGenderExponent B e =
      if ∃ x ∈ B, ∃ y ∈ B, x.1 = e.1.1 ∧ y.1 = e.1.2 then 1 else 0 := by
  simp [blockGenderExponent]

private lemma blockCovWeight_symCorrMatrix_of_card_two {k : ℕ} {m : Fin k → ℕ}
    {B : Finset (MomIdx m)} (hB : B.card = 2) :
    blockCovWeight (symCorrMatrix k) B = MvPolynomial.monomial (blockGenderExponent B) 1 := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hB
  rw [blockCovWeight_pair (symCorrMatrix_isSymm k) hxy]
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
  · simp only [symCorrMatrix, Matrix.of_apply, ne_of_lt hlt, ↓reduceDIte, hlt]
    let e₀ : GenderPair k := ⟨(x.1, y.1), hlt⟩
    have hexp : blockGenderExponent ({x, y} : Finset (MomIdx m)) = Finsupp.single e₀ 1 := by
      ext e
      rw [blockGenderExponent_apply]
      by_cases he : e = e₀
      · subst he
        have hex : ∃ a ∈ ({x, y} : Finset (MomIdx m)),
            ∃ b ∈ ({x, y} : Finset (MomIdx m)), a.1 = x.1 ∧ b.1 = y.1 :=
          ⟨x, by simp, y, by simp, rfl, rfl⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hex).elim), Finsupp.single_eq_same]
      · have hnot : ¬ ∃ a ∈ ({x, y} : Finset (MomIdx m)),
            ∃ b ∈ ({x, y} : Finset (MomIdx m)), a.1 = e.1.1 ∧ b.1 = e.1.2 := by
          rintro ⟨a, ha, b, hb, ha1, hb1⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          have he_lt := e.2
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · omega
          · apply he
            ext <;> simp [e₀, ha1, hb1]
          · omega
          · omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
        simp [Ne.symm he]
    rw [hexp, MvPolynomial.X]
  · simp only [symCorrMatrix, Matrix.of_apply, heq, ↓reduceDIte]
    have hexp : blockGenderExponent ({x, y} : Finset (MomIdx m)) = 0 := by
      ext e
      rw [blockGenderExponent_apply]
      have hnot : ¬ ∃ a ∈ ({x, y} : Finset (MomIdx m)),
          ∃ b ∈ ({x, y} : Finset (MomIdx m)), a.1 = e.1.1 ∧ b.1 = e.1.2 := by
        rintro ⟨a, ha, b, hb, ha1, hb1⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        have he_lt := e.2
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), Finsupp.zero_apply]
    rw [hexp, MvPolynomial.monomial_zero', map_one]
  · simp only [symCorrMatrix, Matrix.of_apply, ne_of_gt hgt, not_lt_of_gt hgt, ↓reduceDIte]
    let e₀ : GenderPair k := ⟨(y.1, x.1), hgt⟩
    have hexp : blockGenderExponent ({x, y} : Finset (MomIdx m)) = Finsupp.single e₀ 1 := by
      ext e
      rw [blockGenderExponent_apply]
      by_cases he : e = e₀
      · subst he
        have hex : ∃ a ∈ ({x, y} : Finset (MomIdx m)),
            ∃ b ∈ ({x, y} : Finset (MomIdx m)), a.1 = y.1 ∧ b.1 = x.1 :=
          ⟨y, by simp, x, by simp, rfl, rfl⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hex).elim), Finsupp.single_eq_same]
      · have hnot : ¬ ∃ a ∈ ({x, y} : Finset (MomIdx m)),
            ∃ b ∈ ({x, y} : Finset (MomIdx m)), a.1 = e.1.1 ∧ b.1 = e.1.2 := by
          rintro ⟨a, ha, b, hb, ha1, hb1⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          have he_lt := e.2
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · omega
          · omega
          · apply he
            ext <;> simp [e₀, ha1, hb1]
          · omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
        simp [Ne.symm he]
    rw [hexp, MvPolynomial.X]

/-- **`k`-Gender Marriage Enumeration Theorem (`main.tex` lines 48–51, 170–183)**:
the coefficient of `∏_{i < j} c_{ij}^{a_{ij}}` in `symMixedMoment (symCorrMatrix k) m` equals the
exact number of complete marriage matchings (pair partitions) of `m₁, ..., m_k` individuals of
genders `S₁, ..., S_k` having `a_{ij}` heterosexual `{S_i, S_j}` marriages for every `i < j`. -/
theorem coeff_symMixedMoment_eq_card_marriages {k : ℕ} (m : Fin k → ℕ) (a : GenderPair k →₀ ℕ) :
    (symMixedMoment (symCorrMatrix k) m).coeff a =
      (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (MomIdx m)) ↦
        P.IsPairing ∧ ∀ e : GenderPair k, crossGenderMarriageCount P e = a e).card := by
  classical
  rw [symMixedMoment_def, ← MvPolynomial.coeffAddMonoidHom_apply, map_sum]
  have hterm (P : Finpartition (Finset.univ : Finset (MomIdx m)))
      (hP : P ∈ Finset.univ.filter Finpartition.IsPairing) :
      MvPolynomial.coeffAddMonoidHom a (∏ B ∈ P.parts, blockCovWeight (symCorrMatrix k) B) =
        if ∀ e : GenderPair k, crossGenderMarriageCount P e = a e then 1 else 0 := by
    have hpair : ∀ B ∈ P.parts, B.card = 2 :=
      Finpartition.isPairing_iff.mp (Finset.mem_filter.mp hP).2
    have hprod : (∏ B ∈ P.parts, blockCovWeight (symCorrMatrix k) B) =
        MvPolynomial.monomial (∑ B ∈ P.parts, blockGenderExponent B) 1 := by
      have hsub : ∀ s : Finset (Finset (MomIdx m)),
          (∀ B ∈ s, B.card = 2) →
            (∏ B ∈ s, blockCovWeight (symCorrMatrix k) B) =
              MvPolynomial.monomial (∑ B ∈ s, blockGenderExponent B) 1 := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert B s hBs ih =>
          rw [Finset.prod_insert hBs, Finset.sum_insert hBs,
            blockCovWeight_symCorrMatrix_of_card_two (hs B (Finset.mem_insert_self B s)),
            ih (fun B' hB' ↦ hs B' (Finset.mem_insert_of_mem hB')),
            MvPolynomial.monomial_mul_monomial, mul_one]
      exact hsub P.parts hpair
    have hsum_eq : (∑ B ∈ P.parts, blockGenderExponent B) = a ↔
        ∀ e : GenderPair k, crossGenderMarriageCount P e = a e := by
      rw [Finsupp.ext_iff]
      refine forall_congr' fun e ↦ ?_
      have heval : (∑ B ∈ P.parts, blockGenderExponent B) e =
          ∑ B ∈ P.parts, blockGenderExponent B e := by
        induction P.parts using Finset.induction_on with
        | empty => simp
        | insert B s hBs ih =>
          rw [Finset.sum_insert hBs, Finset.sum_insert hBs, Finsupp.coe_add, Pi.add_apply, ih]
      rw [heval]
      simp_rw [blockGenderExponent_apply]
      rw [Finset.sum_boole]
      rfl
    rw [hprod, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_monomial]
    by_cases h1 : (∑ B ∈ P.parts, blockGenderExponent B) = a
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd (hsum_eq.mp h1) hn)]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
        ite_eq_right_iff.mpr (fun hp ↦ absurd (hsum_eq.mpr hp) h1)]
  rw [Finset.sum_congr rfl hterm, ← Finset.card_filter, Finset.filter_filter]

/-- Number of same-sex marriages of gender `i : Fin k` in a marriage partition `P` of `MomIdx m`
(`main.tex` line 51). -/
noncomputable def sameGenderMarriageCount {k : ℕ} {m : Fin k → ℕ}
    (P : Finpartition (Finset.univ : Finset (MomIdx m))) (i : Fin k) : ℕ :=
  (P.parts.filter fun B ↦ ∀ x ∈ B, x.1 = i).card

/-- Every complete marriage matching `P` (`P.IsPairing`) consists of `(∑ i, m i) / 2` weddings,
so `2 * P.parts.card = ∑ i, m i` (`main.tex` lines 182, 186, 193). -/
theorem two_mul_parts_card_eq_sum {k : ℕ} {m : Fin k → ℕ}
    {P : Finpartition (Finset.univ : Finset (MomIdx m))} (hP : P.IsPairing) :
    2 * P.parts.card = ∑ i : Fin k, m i := by
  have hsum := P.sum_card_parts
  have hcard : (Finset.univ : Finset (MomIdx m)).card = ∑ i : Fin k, m i := by
    simp [Fintype.card_sigma]
  have h2 : ∑ B ∈ P.parts, B.card = 2 * P.parts.card := by
    rw [Finset.sum_congr rfl fun B hB ↦ Finpartition.isPairing_iff.mp hP B hB,
      Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- **Wedding-Type Conservation (`main.tex` lines 50–51, 186, 193)**:
for any complete marriage matching `P` (`P.IsPairing`), the sum of the `k(k-1)/2` heterosexual
marriage counts and the `k` same-sex marriage counts equals the total number of weddings
`P.parts.card`. -/
theorem marriage_count_sum_eq_parts_card {k : ℕ} {m : Fin k → ℕ}
    {P : Finpartition (Finset.univ : Finset (MomIdx m))} (hP : P.IsPairing) :
    (∑ e : GenderPair k, crossGenderMarriageCount P e) +
        (∑ i : Fin k, sameGenderMarriageCount P i) =
      P.parts.card := by
  classical
  simp only [crossGenderMarriageCount, sameGenderMarriageCount]
  have hc : (∑ e : GenderPair k,
        (P.parts.filter fun B ↦ ∃ x ∈ B, ∃ y ∈ B, x.1 = e.1.1 ∧ y.1 = e.1.2).card) =
      ∑ B ∈ P.parts, ∑ e : GenderPair k,
        (if ∃ x ∈ B, ∃ y ∈ B, x.1 = e.1.1 ∧ y.1 = e.1.2 then 1 else 0) := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hs : (∑ i : Fin k, (P.parts.filter fun B ↦ ∀ x ∈ B, x.1 = i).card) =
      ∑ B ∈ P.parts, ∑ i : Fin k, (if ∀ x ∈ B, x.1 = i then 1 else 0) := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hc, hs, ← Finset.sum_add_distrib]
  have hone : ∀ B ∈ P.parts,
      (∑ e : GenderPair k, (if ∃ x ∈ B, ∃ y ∈ B, x.1 = e.1.1 ∧ y.1 = e.1.2 then 1 else 0)) +
          (∑ i : Fin k, (if ∀ x ∈ B, x.1 = i then 1 else 0)) = 1 := by
    intro B hB
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finpartition.isPairing_iff.mp hP B hB)
    rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
    · have hs0 : (∑ i : Fin k, (if ∀ z ∈ ({x, y} : Finset (MomIdx m)), z.1 = i then 1 else 0)) =
          0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hall ↦ ?_
        have hx := hall x (Finset.mem_insert_self _ _)
        have hy := hall y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        omega
      let e₀ : GenderPair k := ⟨(x.1, y.1), hlt⟩
      have hc1 : (∑ e : GenderPair k,
            (if ∃ a ∈ ({x, y} : Finset (MomIdx m)),
              ∃ b ∈ ({x, y} : Finset (MomIdx m)), a.1 = e.1.1 ∧ b.1 = e.1.2 then 1 else 0)) =
          1 := by
        rw [Finset.sum_eq_single e₀]
        · exact ite_eq_left_iff.mpr fun hn ↦ (hn ⟨x, by simp, y, by simp, rfl, rfl⟩).elim
        · intro e _ hne
          refine ite_eq_right_iff.mpr ?_
          rintro ⟨a, ha, b, hb, ha1, hb1⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          have he_lt := e.2
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · omega
          · exact (hne (Subtype.ext (Prod.ext ha1.symm hb1.symm))).elim
          · omega
          · omega
        · intro h; exact (h (Finset.mem_univ e₀)).elim
      rw [hc1, hs0]
    · have hc0 : (∑ e : GenderPair k,
            (if ∃ a ∈ ({x, y} : Finset (MomIdx m)),
              ∃ b ∈ ({x, y} : Finset (MomIdx m)), a.1 = e.1.1 ∧ b.1 = e.1.2 then 1 else 0)) =
          0 := by
        refine Finset.sum_eq_zero fun e _ ↦ ite_eq_right_iff.mpr ?_
        rintro ⟨a, ha, b, hb, ha1, hb1⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        have he_lt := e.2
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
      have hs1 : (∑ i : Fin k,
            (if ∀ z ∈ ({x, y} : Finset (MomIdx m)), z.1 = i then 1 else 0)) = 1 := by
        rw [Finset.sum_eq_single x.1]
        · refine ite_eq_left_iff.mpr fun hn ↦ (hn fun z hz ↦ ?_).elim
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · rfl
          · exact heq.symm
        · intro i _ hne
          refine ite_eq_right_iff.mpr fun hall ↦ ?_
          exact (hne (hall x (Finset.mem_insert_self _ _)).symm).elim
        · intro h; exact (h (Finset.mem_univ x.1)).elim
      rw [hc0, hs1]
    · have hs0 : (∑ i : Fin k, (if ∀ z ∈ ({x, y} : Finset (MomIdx m)), z.1 = i then 1 else 0)) =
          0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hall ↦ ?_
        have hx := hall x (Finset.mem_insert_self _ _)
        have hy := hall y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        omega
      let e₀ : GenderPair k := ⟨(y.1, x.1), hgt⟩
      have hc1 : (∑ e : GenderPair k,
            (if ∃ a ∈ ({x, y} : Finset (MomIdx m)),
              ∃ b ∈ ({x, y} : Finset (MomIdx m)), a.1 = e.1.1 ∧ b.1 = e.1.2 then 1 else 0)) =
          1 := by
        rw [Finset.sum_eq_single e₀]
        · exact ite_eq_left_iff.mpr fun hn ↦ (hn ⟨y, by simp, x, by simp, rfl, rfl⟩).elim
        · intro e _ hne
          refine ite_eq_right_iff.mpr ?_
          rintro ⟨a, ha, b, hb, ha1, hb1⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          have he_lt := e.2
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · omega
          · omega
          · exact (hne (Subtype.ext (Prod.ext ha1.symm hb1.symm))).elim
          · omega
        · intro h; exact (h (Finset.mem_univ e₀)).elim
      rw [hc1, hs0]
  rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]

/-- **Bivariate Marriage Enumeration (`main.tex` lines 171–172)**:
the coefficient of `c^r` in `symMixedMoment (bivarMatrix X) ![m₁, m₂]` equals the exact number of
ways `m₁` men and `m₂` women can all get married with `r` heterosexual marriages. -/
theorem coeff_bivarMatrix_eq_card_marriages (m₁ m₂ r : ℕ) :
    (symMixedMoment (bivarMatrix (Polynomial.X : Polynomial ℚ)) ![m₁, m₂]).coeff r =
      ((Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (MomIdx ![m₁, m₂])) ↦
        P.IsPairing ∧ crossGenderMarriageCount P ⟨(0, 1), by decide⟩ = r).card : ℚ) := by
  classical
  let e₀ : GenderPair 2 := ⟨(0, 1), by decide⟩
  have he_uniq : ∀ e : GenderPair 2, e = e₀ := by
    rintro ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> first | omega | rfl
  let ev₂ : MvPolynomial (GenderPair 2) ℕ →+* Polynomial ℚ :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℕ ℚ)) (fun _ ↦ Polynomial.X)
  have hmat : (symCorrMatrix 2).map ev₂ = bivarMatrix (Polynomial.X : Polynomial ℚ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symCorrMatrix, ev₂]
  have hev₂_coeff (Q : MvPolynomial (GenderPair 2) ℕ) :
      (ev₂ Q).coeff r = ((Q.coeff (Finsupp.single e₀ r) : ℕ) : ℚ) := by
    dsimp only [ev₂]
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq',
      ← Polynomial.lcoeff_apply (R := ℚ) r, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    have huniv : (Finset.univ : Finset (GenderPair 2)) = {e₀} := by
      ext e; simp [he_uniq e]
    by_cases hmem : Finsupp.single e₀ r ∈ Q.support
    · rw [Finset.sum_eq_single (Finsupp.single e₀ r)]
      · simp [huniv, Polynomial.coeff_X_pow]
      · intro d _ hd_ne
        have hde : d e₀ ≠ r := by
          intro heq
          apply hd_ne
          ext e; rw [he_uniq e, Finsupp.single_eq_same]; exact heq
        simp [huniv, Polynomial.coeff_X_pow, Ne.symm hde]
      · intro h; exact (h hmem).elim
    · have h0 : Q.coeff (Finsupp.single e₀ r) = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [h0, Nat.cast_zero]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hd_ne : d ≠ Finsupp.single e₀ r := fun heq ↦ hmem (heq ▸ hd)
      have hde : d e₀ ≠ r := by
        intro heq
        apply hd_ne
        ext e; rw [he_uniq e, Finsupp.single_eq_same]; exact heq
      simp [huniv, Polynomial.coeff_X_pow, Ne.symm hde]
  rw [← hmat, ← map_symMixedMoment, hev₂_coeff, coeff_symMixedMoment_eq_card_marriages]
  refine congrArg Nat.cast (congrArg Finset.card ?_)
  ext P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right' ⟨fun h ↦ by simpa using h e₀,
    fun h e ↦ by rw [he_uniq e, Finsupp.single_eq_same]; exact h⟩

/-- Exact marriage-enumeration interpretation of `MOM2(c, [m₁, m₂])` (`main.tex` lines 171–172,
186–190). -/
theorem coeff_mom2_eq_card_marriages (m₁ m₂ r : ℕ) :
    (mom2 (Polynomial.X : Polynomial ℚ) m₁ m₂).coeff r =
      ((Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (MomIdx ![m₁, m₂])) ↦
        P.IsPairing ∧ crossGenderMarriageCount P ⟨(0, 1), by decide⟩ = r).card : ℚ) := by
  rw [mom2_eq_symMixedMoment, coeff_bivarMatrix_eq_card_marriages]

/-- Paper bivariate marriage example (`main.tex` lines 186–190): `coeff(MOM2(c, [300, 200]), c,
100)` equals the exact number of complete marriage matchings of `300` men and `200` women with
`100` heterosexual weddings (and `150` same-sex weddings). -/
theorem coeff_mom2_three_hundred_two_hundred :
    (mom2 (Polynomial.X : Polynomial ℚ) 300 200).coeff 100 =
      ((Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (MomIdx ![300, 200])) ↦
        P.IsPairing ∧ crossGenderMarriageCount P ⟨(0, 1), by decide⟩ = 100).card : ℚ) :=
  coeff_mom2_eq_card_marriages 300 200 100

/-! ### 4. Trivariate Closed-Form Marriage Count and the `(20, 20, 20)` Benchmark -/

private noncomputable abbrev triExp (a₁₂ a₁₃ a₂₃ : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a₁₂, a₁₃, a₂₃]

private lemma coeff_X0_mul_triExp (P : MvPolynomial (Fin 3) ℚ) (a₁₂ a₁₃ a₂₃ : ℕ) :
    (MvPolynomial.X 0 * P).coeff (triExp a₁₂ a₁₃ a₂₃) =
      if a₁₂ = 0 then 0 else P.coeff (triExp (a₁₂ - 1) a₁₃ a₂₃) := by
  rcases a₁₂ with _ | a₁₂'
  · simp only [↓reduceIte]
    rw [MvPolynomial.coeff_X_mul']
    have hnot : (0 : Fin 3) ∉ (triExp 0 a₁₃ a₂₃).support := by simp [triExp]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
    have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) =
        MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
    have hadd : triExp (a₁₂' + 1) a₁₃ a₂₃ = Finsupp.single 0 1 + triExp a₁₂' a₁₃ a₂₃ := by
      ext i; fin_cases i <;> simp [triExp, add_comm]
    rw [hX, hadd, MvPolynomial.coeff_monomial_mul, one_mul]

private lemma coeff_X1_mul_triExp (P : MvPolynomial (Fin 3) ℚ) (a₁₂ a₁₃ a₂₃ : ℕ) :
    (MvPolynomial.X 1 * P).coeff (triExp a₁₂ a₁₃ a₂₃) =
      if a₁₃ = 0 then 0 else P.coeff (triExp a₁₂ (a₁₃ - 1) a₂₃) := by
  rcases a₁₃ with _ | a₁₃'
  · simp only [↓reduceIte]
    rw [MvPolynomial.coeff_X_mul']
    have hnot : (1 : Fin 3) ∉ (triExp a₁₂ 0 a₂₃).support := by simp [triExp]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
    have hX : (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) =
        MvPolynomial.monomial (Finsupp.single 1 1) 1 := rfl
    have hadd : triExp a₁₂ (a₁₃' + 1) a₂₃ = Finsupp.single 1 1 + triExp a₁₂ a₁₃' a₂₃ := by
      ext i; fin_cases i <;> simp [triExp, add_comm]
    rw [hX, hadd, MvPolynomial.coeff_monomial_mul, one_mul]

private lemma coeff_X2_mul_triExp (P : MvPolynomial (Fin 3) ℚ) (a₁₂ a₁₃ a₂₃ : ℕ) :
    (MvPolynomial.X 2 * P).coeff (triExp a₁₂ a₁₃ a₂₃) =
      if a₂₃ = 0 then 0 else P.coeff (triExp a₁₂ a₁₃ (a₂₃ - 1)) := by
  rcases a₂₃ with _ | a₂₃'
  · simp only [↓reduceIte]
    rw [MvPolynomial.coeff_X_mul']
    have hnot : (2 : Fin 3) ∉ (triExp a₁₂ a₁₃ 0).support := by simp [triExp]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
    have hX : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ) =
        MvPolynomial.monomial (Finsupp.single 2 1) 1 := rfl
    have hadd : triExp a₁₂ a₁₃ (a₂₃' + 1) = Finsupp.single 2 1 + triExp a₁₂ a₁₃ a₂₃' := by
      ext i; fin_cases i <;> simp [triExp, add_comm]
    rw [hX, hadd, MvPolynomial.coeff_monomial_mul, one_mul]

private lemma coeff_add_eq (d : Fin 3 →₀ ℕ) (P Q : MvPolynomial (Fin 3) ℚ) :
    (P + Q).coeff d = P.coeff d + Q.coeff d := by
  rw [← MvPolynomial.coeffAddMonoidHom_apply, map_add,
    MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeffAddMonoidHom_apply]

private lemma coeff_natCast_mul (d : Fin 3 →₀ ℕ) (n : ℕ) (P : MvPolynomial (Fin 3) ℚ) :
    ((n : MvPolynomial (Fin 3) ℚ) * P).coeff d = (n : ℚ) * P.coeff d := by
  rw [← nsmul_eq_mul, MvPolynomial.coeff_smul, nsmul_eq_mul]

private lemma coeff_Xi_mul_natCast_mul (i : Fin 3) (d : Fin 3 →₀ ℕ) (n : ℕ)
    (P : MvPolynomial (Fin 3) ℚ) :
    (MvPolynomial.X i * (n : MvPolynomial (Fin 3) ℚ) * P).coeff d =
      (n : ℚ) * (MvPolynomial.X i * P).coeff d := by
  rw [mul_comm (MvPolynomial.X i) (n : MvPolynomial (Fin 3) ℚ), mul_assoc, coeff_natCast_mul]

private lemma coeff_ite_zero (d : Fin 3 →₀ ℕ) (p : Prop) [Decidable p]
    (P : MvPolynomial (Fin 3) ℚ) :
    (if p then 0 else P).coeff d = if p then 0 else P.coeff d := by
  split_ifs
  · rw [← MvPolynomial.coeffAddMonoidHom_apply, map_zero]
  · rfl

private noncomputable def triSymCoeff (m₁ m₂ m₃ a₁₂ a₁₃ a₂₃ : ℕ) : ℚ :=
  (symMixedMoment (triMatrix (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ)
    (MvPolynomial.X 1) (MvPolynomial.X 2)) ![m₁, m₂, m₃]).coeff (triExp a₁₂ a₁₃ a₂₃)

private lemma triSymCoeff_eq (m₁ m₂ m₃ a₁₂ a₁₃ a₂₃ : ℕ) :
    (symMixedMoment (triMatrix (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ)
        (MvPolynomial.X 1) (MvPolynomial.X 2)) ![m₁, m₂, m₃]).coeff
      (Finsupp.equivFunOnFinite.symm ![a₁₂, a₁₃, a₂₃]) =
      triSymCoeff m₁ m₂ m₃ a₁₂ a₁₃ a₂₃ := rfl

private lemma triSymCoeff_stein0 (m₁ m₂ m₃ a₁₂ a₁₃ a₂₃ : ℕ) :
    triSymCoeff (m₁ + 1) m₂ m₃ a₁₂ a₁₃ a₂₃ =
      (m₁ : ℚ) * (if m₁ = 0 then 0 else triSymCoeff (m₁ - 1) m₂ m₃ a₁₂ a₁₃ a₂₃) +
        (m₂ : ℚ) * (if a₁₂ = 0 then 0 else if m₂ = 0 then 0 else
          triSymCoeff m₁ (m₂ - 1) m₃ (a₁₂ - 1) a₁₃ a₂₃) +
        (m₃ : ℚ) * (if a₁₃ = 0 then 0 else if m₃ = 0 then 0 else
          triSymCoeff m₁ m₂ (m₃ - 1) a₁₂ (a₁₃ - 1) a₂₃) := by
  unfold triSymCoeff
  rw [symMixedMoment_tri_stein0, coeff_add_eq, coeff_add_eq,
    coeff_natCast_mul, coeff_Xi_mul_natCast_mul, coeff_Xi_mul_natCast_mul,
    coeff_X0_mul_triExp, coeff_X1_mul_triExp, coeff_ite_zero, coeff_ite_zero, coeff_ite_zero]

private lemma triSymCoeff_stein2 (m₁ m₂ m₃ a₁₂ a₁₃ a₂₃ : ℕ) :
    triSymCoeff m₁ m₂ (m₃ + 1) a₁₂ a₁₃ a₂₃ =
      (m₁ : ℚ) * (if a₁₃ = 0 then 0 else if m₁ = 0 then 0 else
          triSymCoeff (m₁ - 1) m₂ m₃ a₁₂ (a₁₃ - 1) a₂₃) +
        (m₂ : ℚ) * (if a₂₃ = 0 then 0 else if m₂ = 0 then 0 else
          triSymCoeff m₁ (m₂ - 1) m₃ a₁₂ a₁₃ (a₂₃ - 1)) +
        (m₃ : ℚ) * (if m₃ = 0 then 0 else triSymCoeff m₁ m₂ (m₃ - 1) a₁₂ a₁₃ a₂₃) := by
  unfold triSymCoeff
  rw [symMixedMoment_tri_stein2, coeff_add_eq, coeff_add_eq,
    coeff_Xi_mul_natCast_mul, coeff_Xi_mul_natCast_mul, coeff_natCast_mul,
    coeff_X1_mul_triExp, coeff_X2_mul_triExp, coeff_ite_zero, coeff_ite_zero, coeff_ite_zero]

private lemma triSymCoeff_zero_m1_of_pos {a₁₂ a₁₃ a₂₃ m₂ m₃ : ℕ} (hpos : 0 < a₁₂ + a₁₃) :
    triSymCoeff 0 m₂ m₃ a₁₂ a₁₃ a₂₃ = 0 := by
  classical
  unfold triSymCoeff
  rw [symMixedMoment_def, ← MvPolynomial.coeffAddMonoidHom_apply, map_sum]
  refine Finset.sum_eq_zero fun P hP ↦ ?_
  have hpair : ∀ B ∈ P.parts, B.card = 2 :=
    Finpartition.isPairing_iff.mp (Finset.mem_filter.mp hP).2
  have hex : ∃ d : ℕ, ∏ B ∈ P.parts, blockCovWeight
      (triMatrix (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) (MvPolynomial.X 1) (MvPolynomial.X 2))
      B = MvPolynomial.monomial (Finsupp.single 2 d) 1 := by
    have hsub : ∀ s : Finset (Finset (MomIdx (![0, m₂, m₃] : Fin 3 → ℕ))),
        (∀ B ∈ s, B.card = 2) → ∃ d : ℕ, ∏ B ∈ s, blockCovWeight
          (triMatrix (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ)
            (MvPolynomial.X 1) (MvPolynomial.X 2)) B =
          MvPolynomial.monomial (Finsupp.single 2 d) 1 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp [MvPolynomial.monomial_zero']⟩
      | insert B s hBs ih =>
        obtain ⟨d, hd⟩ := ih (fun B' hB' ↦ hs B' (Finset.mem_insert_of_mem hB'))
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hs B (Finset.mem_insert_self B s))
        rw [Finset.prod_insert hBs, hd, blockCovWeight_pair (triMatrix_isSymm _ _ _) hxy]
        rcases x with ⟨x1, hx1⟩
        rcases y with ⟨y1, hy1⟩
        fin_cases x1
        · exact Fin.elim0 hx1
        · fin_cases y1
          · exact Fin.elim0 hy1
          · exact ⟨d, by simp⟩
          · refine ⟨d + 1, ?_⟩
            have hX2 : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ) =
                MvPolynomial.monomial (Finsupp.single 2 1) 1 := rfl
            simp [hX2, MvPolynomial.monomial_mul_monomial, Finsupp.single_add, add_comm]
        · fin_cases y1
          · exact Fin.elim0 hy1
          · refine ⟨d + 1, ?_⟩
            have hX2 : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ) =
                MvPolynomial.monomial (Finsupp.single 2 1) 1 := rfl
            simp [hX2, MvPolynomial.monomial_mul_monomial, Finsupp.single_add, add_comm]
          · exact ⟨d, by simp⟩
    exact hsub P.parts hpair
  obtain ⟨d, hd⟩ := hex
  rw [hd, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_monomial,
    ite_eq_right_iff.mpr]
  intro heq
  have h0 := DFunLike.congr_fun heq 0
  have h1 := DFunLike.congr_fun heq 1
  simp [triExp] at h0 h1
  omega

private lemma triSymCoeff_zero_m3_of_pos {a₁₂ a₁₃ a₂₃ m₁ m₂ : ℕ} (hpos : 0 < a₁₃ + a₂₃) :
    triSymCoeff m₁ m₂ 0 a₁₂ a₁₃ a₂₃ = 0 := by
  classical
  unfold triSymCoeff
  rw [symMixedMoment_def, ← MvPolynomial.coeffAddMonoidHom_apply, map_sum]
  refine Finset.sum_eq_zero fun P hP ↦ ?_
  have hpair : ∀ B ∈ P.parts, B.card = 2 :=
    Finpartition.isPairing_iff.mp (Finset.mem_filter.mp hP).2
  have hex : ∃ d : ℕ, ∏ B ∈ P.parts, blockCovWeight
      (triMatrix (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) (MvPolynomial.X 1) (MvPolynomial.X 2))
      B = MvPolynomial.monomial (Finsupp.single 0 d) 1 := by
    have hsub : ∀ s : Finset (Finset (MomIdx (![m₁, m₂, 0] : Fin 3 → ℕ))),
        (∀ B ∈ s, B.card = 2) → ∃ d : ℕ, ∏ B ∈ s, blockCovWeight
          (triMatrix (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ)
            (MvPolynomial.X 1) (MvPolynomial.X 2)) B =
          MvPolynomial.monomial (Finsupp.single 0 d) 1 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp [MvPolynomial.monomial_zero']⟩
      | insert B s hBs ih =>
        obtain ⟨d, hd⟩ := ih (fun B' hB' ↦ hs B' (Finset.mem_insert_of_mem hB'))
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hs B (Finset.mem_insert_self B s))
        rw [Finset.prod_insert hBs, hd, blockCovWeight_pair (triMatrix_isSymm _ _ _) hxy]
        rcases x with ⟨x1, hx1⟩
        rcases y with ⟨y1, hy1⟩
        fin_cases x1 <;> fin_cases y1
        · exact ⟨d, by simp⟩
        · refine ⟨d + 1, ?_⟩
          have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) =
              MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
          simp [hX0, MvPolynomial.monomial_mul_monomial, Finsupp.single_add, add_comm]
        · exact Fin.elim0 hy1
        · refine ⟨d + 1, ?_⟩
          have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) =
              MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
          simp [hX0, MvPolynomial.monomial_mul_monomial, Finsupp.single_add, add_comm]
        · exact ⟨d, by simp⟩
        · exact Fin.elim0 hy1
        · exact Fin.elim0 hx1
        · exact Fin.elim0 hx1
        · exact Fin.elim0 hx1
    exact hsub P.parts hpair
  obtain ⟨d, hd⟩ := hex
  rw [hd, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_monomial,
    ite_eq_right_iff.mpr]
  intro heq
  have h1 := DFunLike.congr_fun heq 1
  have h2 := DFunLike.congr_fun heq 2
  simp [triExp] at h1 h2
  omega

private lemma eval_zero_eq_coeff_zero (P : MvPolynomial (Fin 3) ℚ) :
    MvPolynomial.eval₂ (RingHom.id ℚ) (fun _ : Fin 3 ↦ (0 : ℚ)) P = P.coeff 0 := by
  rw [MvPolynomial.eval₂_eq', Finset.sum_eq_single 0]
  · simp
  · intro d _ hd
    have hsupp : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd
    obtain ⟨i, hi⟩ := hsupp
    have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hp : (∏ j : Fin 3, (0 : ℚ) ^ d j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hdi)
    rw [hp, mul_zero]
  · simp

private lemma triSymCoeff_zero_even (b₁ b₂ b₃ : ℕ) :
    triSymCoeff (2 * b₁) (2 * b₂) (2 * b₃) 0 0 0 *
      ((2 ^ b₁ * b₁ ! * (2 ^ b₂ * b₂ !) * (2 ^ b₃ * b₃ !) : ℕ) : ℚ) =
      ((2 * b₁)! * (2 * b₂)! * (2 * b₃)! : ℕ) := by
  unfold triSymCoeff
  have hexp0 : triExp 0 0 0 = 0 := by ext i; fin_cases i <;> simp [triExp]
  rw [hexp0, ← eval_zero_eq_coeff_zero, ← MvPolynomial.coe_eval₂Hom, map_symMixedMoment]
  have hmat : (triMatrix (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ)
      (MvPolynomial.X 1) (MvPolynomial.X 2)).map
      (MvPolynomial.eval₂Hom (RingHom.id ℚ) (fun _ ↦ 0)) = triMatrix (0 : ℚ) 0 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hmat]
  have hid : ∀ n₁ n₂ n₃ : ℕ,
      symMixedMoment (triMatrix (0 : ℚ) 0 0) ![2 * n₁, 2 * n₂, 2 * n₃] *
        ((2 ^ n₁ * n₁ ! * (2 ^ n₂ * n₂ !) * (2 ^ n₃ * n₃ !) : ℕ) : ℚ) =
        ((2 * n₁)! * (2 * n₂)! * (2 * n₃)! : ℕ) := by
    intro n₁
    induction n₁ with
    | zero =>
      intro n₂
      induction n₂ with
      | zero =>
        intro n₃
        induction n₃ with
        | zero =>
          have h0 : (![2 * 0, 2 * 0, 2 * 0] : Fin 3 → ℕ) = 0 := by
            ext i; fin_cases i <;> rfl
          rw [h0, symMixedMoment_zero]
          norm_num
        | succ n₃ ih₃ =>
          have hidx : 2 * (n₃ + 1) = 2 * n₃ + 1 + 1 := by omega
          rw [hidx]
          have hs2 := symMixedMoment_tri_stein2 (0 : ℚ) 0 0 0 0 (2 * n₃ + 1)
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_one_sub_one] at hs2
          rw [hs2]
          simp only [zero_mul, add_zero, zero_add]
          have hfac : (2 * n₃ + 1 + 1)! = (2 * n₃ + 2) * ((2 * n₃ + 1) * (2 * n₃)!) := by
            rw [Nat.factorial_succ, Nat.factorial_succ]
          have hpow : 2 ^ (n₃ + 1) * (n₃ + 1)! = 2 * (n₃ + 1) * (2 ^ n₃ * n₃ !) := by
            rw [pow_succ, Nat.factorial_succ]; ring
          rw [hfac, hpow]
          have hih3 := ih₃
          push_cast at hih3 ⊢
          linear_combination ((2 * n₃ : ℚ) + 1) * (2 * ((n₃ : ℚ) + 1)) * hih3
      | succ n₂ ih₂ =>
        intro n₃
        have hidx : 2 * (n₂ + 1) = 2 * n₂ + 1 + 1 := by omega
        rw [hidx]
        have hs1 := symMixedMoment_tri_stein1 (0 : ℚ) 0 0 0 (2 * n₂ + 1) (2 * n₃)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_one_sub_one] at hs1
        rw [hs1]
        simp only [zero_mul, add_zero, zero_add]
        have hfac : (2 * n₂ + 1 + 1)! = (2 * n₂ + 2) * ((2 * n₂ + 1) * (2 * n₂)!) := by
          rw [Nat.factorial_succ, Nat.factorial_succ]
        have hpow : 2 ^ (n₂ + 1) * (n₂ + 1)! = 2 * (n₂ + 1) * (2 ^ n₂ * n₂ !) := by
          rw [pow_succ, Nat.factorial_succ]; ring
        rw [hfac, hpow]
        have hih2 := ih₂ n₃
        push_cast at hih2 ⊢
        linear_combination ((2 * n₂ : ℚ) + 1) * (2 * ((n₂ : ℚ) + 1)) * hih2
    | succ n₁ ih₁ =>
      intro n₂ n₃
      have hidx : 2 * (n₁ + 1) = 2 * n₁ + 1 + 1 := by omega
      rw [hidx]
      have hs0 := symMixedMoment_tri_stein0 (0 : ℚ) 0 0 (2 * n₁ + 1) (2 * n₂) (2 * n₃)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_one_sub_one] at hs0
      rw [hs0]
      simp only [zero_mul, add_zero]
      have hfac : (2 * n₁ + 1 + 1)! = (2 * n₁ + 2) * ((2 * n₁ + 1) * (2 * n₁)!) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
      have hpow : 2 ^ (n₁ + 1) * (n₁ + 1)! = 2 * (n₁ + 1) * (2 ^ n₁ * n₁ !) := by
        rw [pow_succ, Nat.factorial_succ]; ring
      rw [hfac, hpow]
      have hih1 := ih₁ n₂ n₃
      push_cast at hih1 ⊢
      linear_combination ((2 * n₁ : ℚ) + 1) * (2 * ((n₁ : ℚ) + 1)) * hih1
  exact hid b₁ b₂ b₃

attribute [irreducible] triSymCoeff

private lemma triSymCoeff_zero_of_lt_m1 {a₁₂ a₁₃ a₂₃ m₁ m₂ m₃ : ℕ}
    (hlt : m₁ < a₁₂ + a₁₃) :
    triSymCoeff m₁ m₂ m₃ a₁₂ a₁₃ a₂₃ = 0 := by
  induction m₁ using Nat.strong_induction_on generalizing a₁₂ a₁₃ a₂₃ m₂ m₃ with
  | ind m₁ ih =>
    rcases m₁ with _ | m₁
    · exact triSymCoeff_zero_m1_of_pos hlt
    · rw [triSymCoeff_stein0]
      have ht1 : (if m₁ = 0 then 0 else triSymCoeff (m₁ - 1) m₂ m₃ a₁₂ a₁₃ a₂₃) = 0 := by
        split_ifs with hm1
        · rfl
        · exact ih (m₁ - 1) (by omega) (by omega)
      have ht2 : (if a₁₂ = 0 then 0 else if m₂ = 0 then 0 else
          triSymCoeff m₁ (m₂ - 1) m₃ (a₁₂ - 1) a₁₃ a₂₃) = 0 := by
        split_ifs with ha12 hm2
        · rfl
        · rfl
        · exact ih m₁ (by omega) (by omega)
      have ht3 : (if a₁₃ = 0 then 0 else if m₃ = 0 then 0 else
          triSymCoeff m₁ m₂ (m₃ - 1) a₁₂ (a₁₃ - 1) a₂₃) = 0 := by
        split_ifs with ha13 hm3
        · rfl
        · rfl
        · exact ih m₁ (by omega) (by omega)
      rw [ht1, ht2, ht3]
      ring

private lemma triSymCoeff_zero_of_lt_m3 {a₁₂ a₁₃ a₂₃ m₁ m₂ m₃ : ℕ}
    (hlt : m₃ < a₁₃ + a₂₃) :
    triSymCoeff m₁ m₂ m₃ a₁₂ a₁₃ a₂₃ = 0 := by
  induction m₃ using Nat.strong_induction_on generalizing a₁₂ a₁₃ a₂₃ m₁ m₂ with
  | ind m₃ ih =>
    rcases m₃ with _ | m₃
    · exact triSymCoeff_zero_m3_of_pos hlt
    · rw [triSymCoeff_stein2]
      have ht1 : (if a₁₃ = 0 then 0 else if m₁ = 0 then 0 else
          triSymCoeff (m₁ - 1) m₂ m₃ a₁₂ (a₁₃ - 1) a₂₃) = 0 := by
        split_ifs with ha13 hm1
        · rfl
        · rfl
        · exact ih m₃ (by omega) (by omega)
      have ht2 : (if a₂₃ = 0 then 0 else if m₂ = 0 then 0 else
          triSymCoeff m₁ (m₂ - 1) m₃ a₁₂ a₁₃ (a₂₃ - 1)) = 0 := by
        split_ifs with ha23 hm2
        · rfl
        · rfl
        · exact ih m₃ (by omega) (by omega)
      have ht3 : (if m₃ = 0 then 0 else triSymCoeff m₁ m₂ (m₃ - 1) a₁₂ a₁₃ a₂₃) = 0 := by
        split_ifs with hm3
        · rfl
        · exact ih (m₃ - 1) (by omega) (by omega)
      rw [ht1, ht2, ht3]
      ring

/-- **Closed-Form Trivariate Marriage Count Formula (`main.tex` lines 172–184)**:
when `m₁ = a₁₂ + a₁₃ + 2 b₁`, `m₂ = a₁₂ + a₂₃ + 2 b₂`, and `m₃ = a₁₃ + a₂₃ + 2 b₃`, the
coefficient of `c₁₂^{a₁₂} c₁₃^{a₁₃} c₂₃^{a₂₃}` in `symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃)
![m₁, m₂, m₃]` satisfies
`coeff * (a₁₂! a₁₃! a₂₃! 2^{b₁} b₁! 2^{b₂} b₂! 2^{b₃} b₃!) = m₁! m₂! m₃!`. -/
theorem coeff_tri_symMixedMoment_formula (a₁₂ a₁₃ a₂₃ b₁ b₂ b₃ : ℕ) :
    let m₁ : ℕ := a₁₂ + a₁₃ + 2 * b₁
    let m₂ : ℕ := a₁₂ + a₂₃ + 2 * b₂
    let m₃ : ℕ := a₁₃ + a₂₃ + 2 * b₃
    (symMixedMoment (triMatrix (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ)
        (MvPolynomial.X 1) (MvPolynomial.X 2)) ![m₁, m₂, m₃]).coeff
        (Finsupp.equivFunOnFinite.symm ![a₁₂, a₁₃, a₂₃]) *
      ((a₁₂ ! * a₁₃ ! * a₂₃ ! * (2 ^ b₁ * b₁ !) * (2 ^ b₂ * b₂ !) * (2 ^ b₃ * b₃ !) : ℕ) : ℚ) =
      ((m₁ ! * m₂ ! * m₃ ! : ℕ) : ℚ) := by
  dsimp only
  simp_rw [triSymCoeff_eq]
  induction htot : a₁₂ + a₁₃ + a₂₃ + b₁ + b₂ + b₃ using Nat.strong_induction_on
    generalizing a₁₂ a₁₃ a₂₃ b₁ b₂ b₃ with
  | ind t ih =>
    rcases a₁₂ with _ | a₁₂'
    · rcases a₁₃ with _ | a₁₃'
      · rcases a₂₃ with _ | a₂₃'
        · simpa using triSymCoeff_zero_even b₁ b₂ b₃
        · -- Case `a₁₂ = 0`, `a₁₃ = 0`, `a₂₃ = a₂₃' + 1`
          simp only [zero_add, Nat.factorial_zero, one_mul]
          let m₃' : ℕ := a₂₃' + 2 * b₃
          have hm₃_eq : a₂₃' + 1 + 2 * b₃ = m₃' + 1 := by omega
          rw [hm₃_eq, triSymCoeff_stein2]
          simp only [↓reduceIte, mul_zero, zero_add, Nat.add_one_ne_zero, Nat.add_one_sub_one]
          have hm₂_ne : a₂₃' + 1 + 2 * b₂ ≠ 0 := by omega
          have hm₂_sub : a₂₃' + 1 + 2 * b₂ - 1 = a₂₃' + 2 * b₂ := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ (hm₂_ne h).elim), hm₂_sub, add_mul]
          let D : ℚ := (((a₂₃' + 1)! * (2 ^ b₁ * b₁ !) * (2 ^ b₂ * b₂ !) *
            (2 ^ b₃ * b₃ !) : ℕ) : ℚ)
          have ht2 : ((a₂₃' + 1 + 2 * b₂ : ℕ) : ℚ) *
              triSymCoeff (2 * b₁) (a₂₃' + 2 * b₂) m₃' 0 0 a₂₃' * D =
              ((a₂₃' + 1 : ℕ) : ℚ) *
                (((2 * b₁)! * (a₂₃' + 1 + 2 * b₂)! * m₃' ! : ℕ) : ℚ) := by
            have hih2 := ih (0 + 0 + a₂₃' + b₁ + b₂ + b₃) (by omega) 0 0 a₂₃' b₁ b₂ b₃ rfl
            simp only [zero_add, Nat.factorial_zero, one_mul] at hih2
            have hfac_a : (a₂₃' + 1)! = (a₂₃' + 1) * a₂₃' ! := Nat.factorial_succ a₂₃'
            have hfac_m2 : (a₂₃' + 1 + 2 * b₂)! = (a₂₃' + 1 + 2 * b₂) * (a₂₃' + 2 * b₂)! := by
              rw [show a₂₃' + 1 + 2 * b₂ = (a₂₃' + 2 * b₂) + 1 by omega, Nat.factorial_succ]
            dsimp only [D, m₃']
            rw [hfac_a, hfac_m2]
            push_cast at hih2 ⊢
            linear_combination ((a₂₃' : ℚ) + 1) * (((a₂₃' : ℚ) + 1) + 2 * (b₂ : ℚ)) * hih2
          have ht3 : (m₃' : ℚ) *
              (if m₃' = 0 then 0 else
                triSymCoeff (2 * b₁) (a₂₃' + 1 + 2 * b₂) (m₃' - 1) 0 0 (a₂₃' + 1)) * D =
              ((2 * b₃ : ℕ) : ℚ) *
                (((2 * b₁)! * (a₂₃' + 1 + 2 * b₂)! * m₃' ! : ℕ) : ℚ) := by
            rcases b₃ with _ | b₃'
            · simp only [mul_zero, Nat.cast_zero, zero_mul]
              by_cases hm3z : m₃' = 0
              · simp [hm3z]
              · rw [ite_eq_right_iff.mpr (fun h ↦ (hm3z h).elim),
                  triSymCoeff_zero_of_lt_m3 (by dsimp [m₃'] at hm3z ⊢; omega)]
                simp
            · have hm3_ne : m₃' ≠ 0 := by dsimp [m₃']; omega
              have hm3_sub : m₃' - 1 = a₂₃' + 1 + 2 * b₃' := by dsimp [m₃']; omega
              rw [ite_eq_right_iff.mpr (fun h ↦ (hm3_ne h).elim), hm3_sub]
              have hih3 := ih (0 + 0 + (a₂₃' + 1) + b₁ + b₂ + b₃') (by omega)
                0 0 (a₂₃' + 1) b₁ b₂ b₃' rfl
              simp only [zero_add, Nat.factorial_zero, one_mul] at hih3
              have hpow : 2 ^ (b₃' + 1) * (b₃' + 1)! = 2 * (b₃' + 1) * (2 ^ b₃' * b₃' !) := by
                rw [pow_succ, Nat.factorial_succ]; ring
              have hfac_m3 : m₃' ! = m₃' * (a₂₃' + 1 + 2 * b₃')! := by
                rw [← hm3_sub]; exact (Nat.mul_factorial_pred hm3_ne).symm
              dsimp only [D]
              rw [hpow, hfac_m3]
              push_cast at hih3 ⊢
              linear_combination (m₃' : ℚ) * (2 * ((b₃' : ℚ) + 1)) * hih3
          change (((a₂₃' + 1 + 2 * b₂ : ℕ) : ℚ) *
                triSymCoeff (2 * b₁) (a₂₃' + 2 * b₂) m₃' 0 0 a₂₃' * D +
              (m₃' : ℚ) * (if m₃' = 0 then 0 else
                triSymCoeff (2 * b₁) (a₂₃' + 1 + 2 * b₂) (m₃' - 1) 0 0 (a₂₃' + 1)) * D) =
            (((2 * b₁)! * (a₂₃' + 1 + 2 * b₂)! * (m₃' + 1)! : ℕ) : ℚ)
          rw [ht2, ht3, Nat.factorial_succ m₃']
          have hm3_def : (m₃' : ℚ) + 1 = ((a₂₃' + 1 : ℕ) : ℚ) + ((2 * b₃ : ℕ) : ℚ) := by
            dsimp [m₃']; push_cast; ring
          push_cast at hm3_def ⊢
          linear_combination
            -(((2 * b₁)! : ℚ) * ((a₂₃' + 1 + 2 * b₂)! : ℚ) * (m₃' ! : ℚ)) * hm3_def
      · -- Case `a₁₂ = 0`, `a₁₃ = a₁₃' + 1`
        simp only [zero_add, Nat.factorial_zero, one_mul]
        let m₁ : ℕ := a₁₃' + 1 + 2 * b₁
        let m₂ : ℕ := a₂₃ + 2 * b₂
        let m₃' : ℕ := a₁₃' + a₂₃ + 2 * b₃
        have hm₃_eq : a₁₃' + 1 + a₂₃ + 2 * b₃ = m₃' + 1 := by omega
        change triSymCoeff m₁ m₂ (a₁₃' + 1 + a₂₃ + 2 * b₃) 0 (a₁₃' + 1) a₂₃ * _ =
          ((m₁ ! * m₂ ! * (a₁₃' + 1 + a₂₃ + 2 * b₃)! : ℕ) : ℚ)
        rw [hm₃_eq, triSymCoeff_stein2]
        have hm₁_ne : m₁ ≠ 0 := by dsimp [m₁]; omega
        have hm₁_sub : m₁ - 1 = a₁₃' + 2 * b₁ := by dsimp [m₁]; omega
        simp only [Nat.add_one_ne_zero, hm₁_ne, ↓reduceIte, Nat.add_one_sub_one, hm₁_sub]
        let D : ℚ := (((a₁₃' + 1)! * a₂₃ ! * (2 ^ b₁ * b₁ !) * (2 ^ b₂ * b₂ !) *
          (2 ^ b₃ * b₃ !) : ℕ) : ℚ)
        rw [add_mul, add_mul]
        have ht1 : (m₁ : ℚ) * triSymCoeff (a₁₃' + 2 * b₁) m₂ m₃' 0 a₁₃' a₂₃ * D =
            ((a₁₃' + 1 : ℕ) : ℚ) * ((m₁ ! * m₂ ! * m₃' ! : ℕ) : ℚ) := by
          have hih1 := ih (0 + a₁₃' + a₂₃ + b₁ + b₂ + b₃) (by omega) 0 a₁₃' a₂₃ b₁ b₂ b₃ rfl
          simp only [zero_add, Nat.factorial_zero, one_mul] at hih1
          have hfac_a : (a₁₃' + 1)! = (a₁₃' + 1) * a₁₃' ! := Nat.factorial_succ a₁₃'
          have hfac_m1 : m₁ ! = m₁ * (a₁₃' + 2 * b₁)! := by
            rw [← hm₁_sub]; exact (Nat.mul_factorial_pred hm₁_ne).symm
          dsimp only [D, m₂, m₃']
          rw [hfac_a, hfac_m1]
          push_cast at hih1 ⊢
          linear_combination ((a₁₃' : ℚ) + 1) * (m₁ : ℚ) * hih1
        have ht2 : (m₂ : ℚ) * (if a₂₃ = 0 then 0 else if m₂ = 0 then 0 else
            triSymCoeff m₁ (m₂ - 1) m₃' 0 (a₁₃' + 1) (a₂₃ - 1)) * D =
            (a₂₃ : ℚ) * ((m₁ ! * m₂ ! * m₃' ! : ℕ) : ℚ) := by
          rcases a₂₃ with _ | a₂₃'
          · simp
          · have hm₂_ne : m₂ ≠ 0 := by dsimp [m₂]; omega
            have hm₂_sub : m₂ - 1 = a₂₃' + 2 * b₂ := by dsimp [m₂]; omega
            simp only [Nat.add_one_ne_zero, hm₂_ne, ↓reduceIte, Nat.add_one_sub_one, hm₂_sub]
            have hih2 := ih (0 + (a₁₃' + 1) + a₂₃' + b₁ + b₂ + b₃) (by omega)
              0 (a₁₃' + 1) a₂₃' b₁ b₂ b₃ rfl
            simp only [zero_add, Nat.factorial_zero, one_mul] at hih2
            have hm₃'_eq : a₁₃' + 1 + a₂₃' + 2 * b₃ = m₃' := by dsimp [m₃']; omega
            rw [hm₃'_eq] at hih2
            have hfac_a : (a₂₃' + 1)! = (a₂₃' + 1) * a₂₃' ! := Nat.factorial_succ a₂₃'
            have hfac_m2 : m₂ ! = m₂ * (a₂₃' + 2 * b₂)! := by
              rw [← hm₂_sub]; exact (Nat.mul_factorial_pred hm₂_ne).symm
            dsimp only [D, m₁] at hih2 ⊢
            rw [hfac_a, hfac_m2]
            push_cast at hih2 ⊢
            linear_combination ((a₂₃' : ℚ) + 1) * (m₂ : ℚ) * hih2
        have ht3 : (m₃' : ℚ) * (if m₃' = 0 then 0 else
            triSymCoeff m₁ m₂ (m₃' - 1) 0 (a₁₃' + 1) a₂₃) * D =
            ((2 * b₃ : ℕ) : ℚ) * ((m₁ ! * m₂ ! * m₃' ! : ℕ) : ℚ) := by
          rcases b₃ with _ | b₃'
          · simp only [mul_zero, Nat.cast_zero, zero_mul]
            by_cases hm3z : m₃' = 0
            · simp [hm3z]
            · rw [ite_eq_right_iff.mpr (fun h ↦ (hm3z h).elim),
                triSymCoeff_zero_of_lt_m3 (by dsimp [m₃'] at hm3z ⊢; omega)]
              simp
          · have hm3_ne : m₃' ≠ 0 := by dsimp [m₃']; omega
            have hm3_sub : m₃' - 1 = a₁₃' + 1 + a₂₃ + 2 * b₃' := by dsimp [m₃']; omega
            rw [ite_eq_right_iff.mpr (fun h ↦ (hm3_ne h).elim), hm3_sub]
            have hih3 := ih (0 + (a₁₃' + 1) + a₂₃ + b₁ + b₂ + b₃') (by omega)
              0 (a₁₃' + 1) a₂₃ b₁ b₂ b₃' rfl
            simp only [zero_add, Nat.factorial_zero, one_mul] at hih3
            have hpow : 2 ^ (b₃' + 1) * (b₃' + 1)! = 2 * (b₃' + 1) * (2 ^ b₃' * b₃' !) := by
              rw [pow_succ, Nat.factorial_succ]; ring
            have hfac_m3 : m₃' ! = m₃' * (a₁₃' + 1 + a₂₃ + 2 * b₃')! := by
              rw [← hm3_sub]; exact (Nat.mul_factorial_pred hm3_ne).symm
            dsimp only [D, m₁, m₂] at hih3 ⊢
            rw [hpow, hfac_m3]
            push_cast at hih3 ⊢
            linear_combination (m₃' : ℚ) * (2 * ((b₃' : ℚ) + 1)) * hih3
        change (m₁ : ℚ) * triSymCoeff (a₁₃' + 2 * b₁) m₂ m₃' 0 a₁₃' a₂₃ * D +
            (m₂ : ℚ) * (if a₂₃ = 0 then 0 else if m₂ = 0 then 0 else
              triSymCoeff m₁ (m₂ - 1) m₃' 0 (a₁₃' + 1) (a₂₃ - 1)) * D +
            (m₃' : ℚ) * (if m₃' = 0 then 0 else
              triSymCoeff m₁ m₂ (m₃' - 1) 0 (a₁₃' + 1) a₂₃) * D =
          ((m₁ ! * m₂ ! * (m₃' + 1)! : ℕ) : ℚ)
        rw [ht1, ht2, ht3, Nat.factorial_succ m₃']
        have hm3_def : (m₃' : ℚ) + 1 =
            ((a₁₃' + 1 : ℕ) : ℚ) + (a₂₃ : ℚ) + ((2 * b₃ : ℕ) : ℚ) := by
          dsimp [m₃']; push_cast; ring
        push_cast at hm3_def ⊢
        linear_combination -((m₁ ! : ℚ) * (m₂ ! : ℚ) * (m₃' ! : ℚ)) * hm3_def
    · -- Case `a₁₂ = a₁₂' + 1`
      let m₁' : ℕ := a₁₂' + a₁₃ + 2 * b₁
      let m₂ : ℕ := a₁₂' + 1 + a₂₃ + 2 * b₂
      let m₃ : ℕ := a₁₃ + a₂₃ + 2 * b₃
      have hm₁_eq : a₁₂' + 1 + a₁₃ + 2 * b₁ = m₁' + 1 := by omega
      change triSymCoeff (a₁₂' + 1 + a₁₃ + 2 * b₁) m₂ m₃ (a₁₂' + 1) a₁₃ a₂₃ * _ =
        (((a₁₂' + 1 + a₁₃ + 2 * b₁)! * m₂ ! * m₃ ! : ℕ) : ℚ)
      rw [hm₁_eq, triSymCoeff_stein0]
      have hm₂_ne : m₂ ≠ 0 := by dsimp [m₂]; omega
      have hm₂_sub : m₂ - 1 = a₁₂' + a₂₃ + 2 * b₂ := by dsimp [m₂]; omega
      simp only [Nat.add_one_ne_zero, hm₂_ne, ↓reduceIte, Nat.add_one_sub_one, hm₂_sub]
      let D : ℚ := (((a₁₂' + 1)! * a₁₃ ! * a₂₃ ! * (2 ^ b₁ * b₁ !) * (2 ^ b₂ * b₂ !) *
        (2 ^ b₃ * b₃ !) : ℕ) : ℚ)
      rw [add_mul, add_mul]
      have ht1 : (m₁' : ℚ) * (if m₁' = 0 then 0 else
          triSymCoeff (m₁' - 1) m₂ m₃ (a₁₂' + 1) a₁₃ a₂₃) * D =
          ((2 * b₁ : ℕ) : ℚ) * ((m₁' ! * m₂ ! * m₃ ! : ℕ) : ℚ) := by
        rcases b₁ with _ | b₁'
        · simp only [mul_zero, Nat.cast_zero, zero_mul]
          by_cases hm1z : m₁' = 0
          · simp [hm1z]
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hm1z h).elim),
              triSymCoeff_zero_of_lt_m1 (by dsimp [m₁'] at hm1z ⊢; omega)]
            simp
        · have hm1_ne : m₁' ≠ 0 := by dsimp [m₁']; omega
          have hm1_sub : m₁' - 1 = a₁₂' + 1 + a₁₃ + 2 * b₁' := by dsimp [m₁']; omega
          rw [ite_eq_right_iff.mpr (fun h ↦ (hm1_ne h).elim), hm1_sub]
          have hih1 := ih ((a₁₂' + 1) + a₁₃ + a₂₃ + b₁' + b₂ + b₃) (by omega)
            (a₁₂' + 1) a₁₃ a₂₃ b₁' b₂ b₃ rfl
          have hpow : 2 ^ (b₁' + 1) * (b₁' + 1)! = 2 * (b₁' + 1) * (2 ^ b₁' * b₁' !) := by
            rw [pow_succ, Nat.factorial_succ]; ring
          have hfac_m1 : m₁' ! = m₁' * (a₁₂' + 1 + a₁₃ + 2 * b₁')! := by
            rw [← hm1_sub]; exact (Nat.mul_factorial_pred hm1_ne).symm
          dsimp only [D, m₂, m₃] at hih1 ⊢
          rw [hpow, hfac_m1]
          push_cast at hih1 ⊢
          linear_combination (m₁' : ℚ) * (2 * ((b₁' : ℚ) + 1)) * hih1
      have ht2 : (m₂ : ℚ) * triSymCoeff m₁' (a₁₂' + a₂₃ + 2 * b₂) m₃ a₁₂' a₁₃ a₂₃ * D =
          ((a₁₂' + 1 : ℕ) : ℚ) * ((m₁' ! * m₂ ! * m₃ ! : ℕ) : ℚ) := by
        have hih2 := ih (a₁₂' + a₁₃ + a₂₃ + b₁ + b₂ + b₃) (by omega)
          a₁₂' a₁₃ a₂₃ b₁ b₂ b₃ rfl
        have hfac_a : (a₁₂' + 1)! = (a₁₂' + 1) * a₁₂' ! := Nat.factorial_succ a₁₂'
        have hfac_m2 : m₂ ! = m₂ * (a₁₂' + a₂₃ + 2 * b₂)! := by
          rw [← hm₂_sub]; exact (Nat.mul_factorial_pred hm₂_ne).symm
        dsimp only [D, m₁', m₃] at hih2 ⊢
        rw [hfac_a, hfac_m2]
        push_cast at hih2 ⊢
        linear_combination ((a₁₂' : ℚ) + 1) * (m₂ : ℚ) * hih2
      have ht3 : (m₃ : ℚ) * (if a₁₃ = 0 then 0 else if m₃ = 0 then 0 else
          triSymCoeff m₁' m₂ (m₃ - 1) (a₁₂' + 1) (a₁₃ - 1) a₂₃) * D =
          (a₁₃ : ℚ) * ((m₁' ! * m₂ ! * m₃ ! : ℕ) : ℚ) := by
        rcases a₁₃ with _ | a₁₃'
        · simp
        · have hm₃_ne : m₃ ≠ 0 := by dsimp [m₃]; omega
          have hm₃_sub : m₃ - 1 = a₁₃' + a₂₃ + 2 * b₃ := by dsimp [m₃]; omega
          simp only [Nat.add_one_ne_zero, hm₃_ne, ↓reduceIte, Nat.add_one_sub_one, hm₃_sub]
          have hih3 := ih ((a₁₂' + 1) + a₁₃' + a₂₃ + b₁ + b₂ + b₃) (by omega)
            (a₁₂' + 1) a₁₃' a₂₃ b₁ b₂ b₃ rfl
          have hm₁'_eq : a₁₂' + 1 + a₁₃' + 2 * b₁ = m₁' := by dsimp [m₁']; omega
          rw [hm₁'_eq] at hih3
          have hfac_a : (a₁₃' + 1)! = (a₁₃' + 1) * a₁₃' ! := Nat.factorial_succ a₁₃'
          have hfac_m3 : m₃ ! = m₃ * (a₁₃' + a₂₃ + 2 * b₃)! := by
            rw [← hm₃_sub]; exact (Nat.mul_factorial_pred hm₃_ne).symm
          dsimp only [D, m₂] at hih3 ⊢
          rw [hfac_a, hfac_m3]
          push_cast at hih3 ⊢
          linear_combination ((a₁₃' : ℚ) + 1) * (m₃ : ℚ) * hih3
      change (m₁' : ℚ) * (if m₁' = 0 then 0 else
            triSymCoeff (m₁' - 1) m₂ m₃ (a₁₂' + 1) a₁₃ a₂₃) * D +
          (m₂ : ℚ) * triSymCoeff m₁' (a₁₂' + a₂₃ + 2 * b₂) m₃ a₁₂' a₁₃ a₂₃ * D +
          (m₃ : ℚ) * (if a₁₃ = 0 then 0 else if m₃ = 0 then 0 else
            triSymCoeff m₁' m₂ (m₃ - 1) (a₁₂' + 1) (a₁₃ - 1) a₂₃) * D =
        (((m₁' + 1)! * m₂ ! * m₃ ! : ℕ) : ℚ)
      rw [ht1, ht2, ht3, Nat.factorial_succ m₁']
      have hm1_def : (m₁' : ℚ) + 1 =
          ((2 * b₁ : ℕ) : ℚ) + ((a₁₂' + 1 : ℕ) : ℚ) + (a₁₃ : ℚ) := by
        dsimp [m₁']; push_cast; ring
      push_cast at hm1_def ⊢
      linear_combination -((m₁' ! : ℚ) * (m₂ ! : ℚ) * (m₃ ! : ℚ)) * hm1_def

private lemma twenty_marriage_arith :
    (((20 : ℕ)! * (20 : ℕ)! * (20 : ℕ)! : ℕ) : ℚ) =
      ((444975998773143505634352562176000000000 : ℕ) : ℚ) *
        (((9 : ℕ)! * (7 : ℕ)! * (5 : ℕ)! *
          (2 ^ 2 * (2 : ℕ)!) * (2 ^ 3 * (3 : ℕ)!) * (2 ^ 4 * (4 : ℕ)!) : ℕ) : ℚ) := by
  have hnat :
      (20 : ℕ)! * (20 : ℕ)! * (20 : ℕ)! =
        444975998773143505634352562176000000000 *
          ((9 : ℕ)! * (7 : ℕ)! * (5 : ℕ)! *
            (2 ^ 2 * (2 : ℕ)!) * (2 ^ 3 * (3 : ℕ)!) * (2 ^ 4 * (4 : ℕ)!)) := by
    norm_num [Nat.factorial]
  rw [hnat, Nat.cast_mul]

private lemma mul_right_cancel_natCast_rat {a c : ℚ} {n : ℕ}
    (h : a * ((n : ℕ) : ℚ) = c * ((n : ℕ) : ℚ)) (hn : n ≠ 0) : a = c :=
  mul_right_cancel₀ (Nat.cast_ne_zero.mpr hn) h

/-- **Paper Trivariate Marriage Benchmark (`main.tex` lines 192–200)**:
in a 3-gender society with `20` individuals of each gender `S₁, S₂, S₃`, the exact number of ways
all `60` individuals can get married (`30` weddings) with `9` `{S₁, S₂}` weddings, `7` `{S₁, S₃}`
weddings, and `5` `{S₂, S₃}` weddings (and `9` same-sex weddings) is
`444975998773143505634352562176000000000`. -/
theorem trivariate_twenty_marriage_count :
    (symMixedMoment (triMatrix (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ)
        (MvPolynomial.X 1) (MvPolynomial.X 2)) ![20, 20, 20]).coeff
        (Finsupp.equivFunOnFinite.symm ![9, 7, 5]) =
      ((444975998773143505634352562176000000000 : ℕ) : ℚ) := by
  rw [triSymCoeff_eq]
  have hform := coeff_tri_symMixedMoment_formula 9 7 5 2 3 4
  dsimp only at hform
  rw [triSymCoeff_eq, twenty_marriage_arith] at hform
  have hdenom_ne :
      (9 : ℕ)! * (7 : ℕ)! * (5 : ℕ)! *
        (2 ^ 2 * (2 : ℕ)!) * (2 ^ 3 * (3 : ℕ)!) * (2 ^ 4 * (4 : ℕ)!) ≠ 0 := by
    norm_num [Nat.factorial]
  exact mul_right_cancel_natCast_rat hform hdenom_ne

/-- Exact match between `MOM3(c12, c13, c23, [20, 20, 20])` and the paper's `3`-gender marriage
count at `(9, 7, 5)` (`main.tex` lines 195–199). -/
theorem mom3Sym_twenty_marriage_count :
    mom3Sym 20 20 20 =
      algebraMap (MvPolynomial (Fin 3) ℚ) TriSymField
        (symMixedMoment (triMatrix (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2))
          ![20, 20, 20]) :=
  mom3Sym_eq_symMixedMoment 20 20 20

private def triGenderEquiv : GenderPair 3 ≃ Fin 3 where
  toFun e := if e.1.1 = 0 then (if e.1.2 = 1 then 0 else 1) else 2
  invFun := ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩]
  left_inv := by
    rintro ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> first | omega | rfl
  right_inv k := by fin_cases k <;> rfl

/-- **Trivariate Marriage Enumeration (`main.tex` lines 172–184)**:
the coefficient of `c₁₂^{a₁₂} c₁₃^{a₁₃} c₂₃^{a₂₃}` in
`symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁, m₂, m₃]` equals the exact number of complete
marriage matchings of `(m₁, m₂, m₃)` individuals of genders `S₁, S₂, S₃` having `a₁₂` `{S₁, S₂}`
marriages, `a₁₃` `{S₁, S₃}` marriages, and `a₂₃` `{S₂, S₃}` marriages. -/
theorem coeff_triMatrix_eq_card_marriages (m₁ m₂ m₃ a₁₂ a₁₃ a₂₃ : ℕ) :
    (symMixedMoment (triMatrix (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ)
        (MvPolynomial.X 1) (MvPolynomial.X 2)) ![m₁, m₂, m₃]).coeff
        (Finsupp.equivFunOnFinite.symm ![a₁₂, a₁₃, a₂₃]) =
      ((Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (MomIdx ![m₁, m₂, m₃])) ↦
        P.IsPairing ∧
          crossGenderMarriageCount P ⟨(0, 1), by decide⟩ = a₁₂ ∧
          crossGenderMarriageCount P ⟨(0, 2), by decide⟩ = a₁₃ ∧
          crossGenderMarriageCount P ⟨(1, 2), by decide⟩ = a₂₃).card : ℚ) := by
  classical
  let ev₃ : MvPolynomial (GenderPair 3) ℕ →+* MvPolynomial (Fin 3) ℚ :=
    (MvPolynomial.map (algebraMap ℕ ℚ)).comp (MvPolynomial.rename triGenderEquiv).toRingHom
  have hmat : (symCorrMatrix 3).map ev₃ =
      triMatrix (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ)
        (MvPolynomial.X 1) (MvPolynomial.X 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symCorrMatrix, ev₃, triGenderEquiv]
  let a₀ : GenderPair 3 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun e ↦ ![a₁₂, a₁₃, a₂₃] (triGenderEquiv e)
  have hmap_a₀ : Finsupp.mapDomain triGenderEquiv a₀ =
      Finsupp.equivFunOnFinite.symm ![a₁₂, a₁₃, a₂₃] := by
    ext k
    rw [Finsupp.mapDomain_equiv_apply]
    fin_cases k <;> rfl
  rw [← hmat, ← map_symMixedMoment, ← hmap_a₀]
  change (MvPolynomial.map (algebraMap ℕ ℚ)
      (MvPolynomial.rename triGenderEquiv
        (symMixedMoment (symCorrMatrix 3) ![m₁, m₂, m₃]))).coeff
      (Finsupp.mapDomain triGenderEquiv a₀) = _
  rw [MvPolynomial.coeff_map,
    MvPolynomial.coeff_rename_mapDomain triGenderEquiv triGenderEquiv.injective,
    coeff_symMixedMoment_eq_card_marriages]
  refine congrArg Nat.cast (congrArg Finset.card ?_)
  ext P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right' ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h01, h02, h12⟩ e ↦ ?_⟩
  · simpa [a₀, triGenderEquiv] using h ⟨(0, 1), by decide⟩
  · simpa [a₀, triGenderEquiv] using h ⟨(0, 2), by decide⟩
  · simpa [a₀, triGenderEquiv] using h ⟨(1, 2), by decide⟩
  · rcases e with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> dsimp at hij
    · omega
    · simpa [a₀, triGenderEquiv] using h01
    · simpa [a₀, triGenderEquiv] using h02
    · omega
    · omega
    · simpa [a₀, triGenderEquiv] using h12
    · omega
    · omega
    · omega

/-- Combinatorial `(20, 20, 20)` marriage benchmark (`main.tex` lines 192–200): the exact
cardinality of complete marriage matchings of `20` individuals of each gender `S₁, S₂, S₃` with
`(9, 7, 5)` cross-gender weddings equals `444975998773143505634352562176000000000`. -/
theorem trivariate_twenty_marriage_card :
    (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (MomIdx ![20, 20, 20])) ↦
      P.IsPairing ∧
        crossGenderMarriageCount P ⟨(0, 1), by decide⟩ = 9 ∧
        crossGenderMarriageCount P ⟨(0, 2), by decide⟩ = 7 ∧
        crossGenderMarriageCount P ⟨(1, 2), by decide⟩ = 5).card =
      444975998773143505634352562176000000000 := by
  apply Nat.cast_injective (R := ℚ)
  rw [← coeff_triMatrix_eq_card_marriages, trivariate_twenty_marriage_count]

/-- **Counterexample for `README.md#formalization-notes` (`main.tex` line 174)**:
at `(m₁, m₂, m₃) = (20, 20, 20)` (whose total `20 + 20 + 20 = 60` is even, satisfying line 182)
and `(a₁₂, a₁₃, a₂₃) = (9, 7, 5)` (`main.tex` lines 192–200), the coefficient of the literal
unedited monomial `c₁₂^{a₁₂} c₁₃^{a₂₃} c₂₃^{a₂₃} = c₁₂^9 c₁₃^5 c₂₃^5` (`![9, 5, 5]`) in
`symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![20, 20, 20]` is strictly unequal to the exact number of
`(9, 7, 5)` marriage matchings. -/
theorem trivariate_twenty_marriage_typo_ne :
    Even ((20 : ℕ) + 20 + 20) ∧
      (symMixedMoment (triMatrix (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ)
          (MvPolynomial.X 1) (MvPolynomial.X 2)) ![20, 20, 20]).coeff
          (Finsupp.equivFunOnFinite.symm ![9, 5, 5]) ≠
        ((Finset.univ.filter
            fun P : Finpartition (Finset.univ : Finset (MomIdx ![20, 20, 20])) ↦
              P.IsPairing ∧
                crossGenderMarriageCount P ⟨(0, 1), by decide⟩ = 9 ∧
                crossGenderMarriageCount P ⟨(0, 2), by decide⟩ = 7 ∧
                crossGenderMarriageCount P ⟨(1, 2), by decide⟩ = 5).card : ℚ) := by
  refine ⟨by decide, ?_⟩
  rw [← coeff_triMatrix_eq_card_marriages, trivariate_twenty_marriage_count, triSymCoeff_eq]
  intro heq
  have hform955 := coeff_tri_symMixedMoment_formula 9 5 5 3 3 5
  dsimp only at hform955
  rw [triSymCoeff_eq, heq, twenty_marriage_arith] at hform955
  have hbad :
      ((444975998773143505634352562176000000000 : ℕ) : ℚ) *
        (((9 : ℕ)! * (5 : ℕ)! * (5 : ℕ)! *
          (2 ^ 3 * (3 : ℕ)!) * (2 ^ 3 * (3 : ℕ)!) * (2 ^ 5 * (5 : ℕ)!) : ℕ) : ℚ) ≠
      ((444975998773143505634352562176000000000 : ℕ) : ℚ) *
        (((9 : ℕ)! * (7 : ℕ)! * (5 : ℕ)! *
          (2 ^ 2 * (2 : ℕ)!) * (2 ^ 3 * (3 : ℕ)!) * (2 ^ 4 * (4 : ℕ)!) : ℕ) : ℚ) := by
    norm_num [Nat.factorial]
  exact hbad hform955

end Papers.arxiv_2202_09900
