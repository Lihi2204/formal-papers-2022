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

public import PaperLib.InformationTheory.Coding.GabidulinTensorRank
public import Papers.arxiv_2201_08242.LargeFieldRank
public import Papers.arxiv_2201_08242.SmallFieldCases

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Main Theorem, Section 3 Recalls, Joint Realizations, and Counterexamples

This module completes the formalization of `arXiv:2201.08242` (*Non-minimum tensor rank Gabidulin
codes*, D. Bartoli, G. Zini, and F. Zullo) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Theorem  (`main.tex:102–106`) and Remark 5.1 (`main.tex:528–530`)**:
   assembling the lower bound `codeTensorRank_gabidulin_four_two_ge_eleven` (`LowerBound.lean`),
   the large-field upper bound `codeTensorRank_gabidulin_four_two_eq_eleven`
   (`LargeFieldRank.lean`), and the small-field Table 1 rows `table_row4_n4_k2_q2`,
   `table_row5_n4_k2_q3`, and `table_row6_n4_k2_q4` (`SmallFieldCases.lean`) into
   `main_gabidulin_four_two`, `thm_main3`, and `thm_main3_dichotomy`.
2. **Prime-power non-vacuity (`exists_thm_main3_witness`)**: proving that for every prime power
   `q` (`IsPrimePow q`), there exist a finite field `F` of cardinality `q`, a degree-four extension
   `E / F`, a basis `b : Module.Basis (Fin 4) F E`, and an 8-dimensional generalized Gabidulin
   code `C` jointly satisfying every hypothesis and conclusion of `thm_main3`.
3. **Section 3 (`main.tex:167–217`) 1:1 recalls**: `prop_tenrank`,
   `thm_kru`, `prop_equiv_rect` and `prop_equiv_square`,
   `thm_gabidulin_kruskal_lower` (`main.tex:198–200`), `thm_byrne_neri_upper`
   (`main.tex:211–213`), and `thm_byrne_cotardo_sub_one` (`main.tex:215–217`).
4. **Compiling counterexamples and repairs**:
   * `erratum_line203_boundary_counterexample`: refuting the claim at `main.tex:203` that
     $\mathrm{trk}(\mathcal{G}_{1,s}) > 2n - 1$ whenever $q \le 2n - 2$, using the boundary witness
     `q = 2, n = 2` (`codeTensorRank = 3 = 2n - 1`).
   * `erratum_sec42_printed_alpha_failure` and
     `erratum_sec42_printed_alpha_counterexample_E5_4`: proving that omitting $1/\beta_i$ in the
     printed formula of `main.tex:413–414` violates both `(eq:condbeta3q-12)` (`main.tex:335`) and
     Step-1 $\mathbb{F}_q$-span membership (`main.tex:419`), while dividing by $\beta_i$ restores
     both.

## Main declarations

* `Papers.arxiv_2201_08242.main_gabidulin_four_two`: main rank and non-MTR result for `k = 2`.
* `Papers.arxiv_2201_08242.thm_main3`: main rank and non-MTR result for arbitrary `k : ℕ` given
  `Module.finrank F (RankMetric.genGabidulinCode F E b s k) = 8`.
* `Papers.arxiv_2201_08242.thm_main3_dichotomy`: exhaustive `(q = 2, trk = 12)` vs
  `(3 ≤ q, trk = 11)` disjunction together with `¬ RankMetric.IsMTR C`.
* `Papers.arxiv_2201_08242.exists_thm_main3_witness`: joint non-vacuity for every prime power
  `q`.
* `Papers.arxiv_2201_08242.prop_tenrank`, `Papers.arxiv_2201_08242.thm_kru`,
  `Papers.arxiv_2201_08242.prop_equiv_rect`, `Papers.arxiv_2201_08242.prop_equiv_square`,
  `Papers.arxiv_2201_08242.thm_gabidulin_kruskal_lower`,
  `Papers.arxiv_2201_08242.thm_byrne_neri_upper`,
  `Papers.arxiv_2201_08242.thm_byrne_cotardo_sub_one`: Section 3 1:1 recalls.
* `Papers.arxiv_2201_08242.erratum_line203_boundary_counterexample`,
  `Papers.arxiv_2201_08242.erratum_sec42_printed_alpha_failure`,
  `Papers.arxiv_2201_08242.erratum_sec42_printed_alpha_counterexample_E5_4`: compiling
  counterexamples and repairs.

## Source correspondence

* `arXiv:2201.08242` (`main.tex`):
  *  (`main.tex:102–106`) and Remark 5.1 (`main.tex:528–530`):
    `main_gabidulin_four_two`, `thm_main3`, `thm_main3_dichotomy`
  *  (`main.tex:167–174`): `prop_tenrank`
  *  (`main.tex:179–182`): `thm_kru`
  *  (`main.tex:187–189`): `prop_equiv_rect`, `prop_equiv_square`
  * Generalized Gabidulin Kruskal lower bound (`main.tex:198–200`):
    `thm_gabidulin_kruskal_lower`
  * Byrne–Neri–Ravagnani–Sheekey upper bound (`main.tex:211–213`): `thm_byrne_neri_upper`
  * Byrne–Cotardo `k = n - 1` formula (`main.tex:215–217`): `thm_byrne_cotardo_sub_one`
  * Boundary claim (`main.tex:203`): `erratum_line203_boundary_counterexample`
  * Section 4.2 formula (`main.tex:413–414`): `erratum_sec42_printed_alpha_failure`,
    `erratum_sec42_printed_alpha_counterexample_E5_4`

## Formalization notes

See `Papers/arxiv_2201_08242/README.md` (section Formalization Notes) for full details on
`main.tex:203`, `main.tex:212`, `main.tex:413–414`, and Table 1 Rows 5–7 (`main.tex:508–521`).
-/

public section

namespace Papers.arxiv_2201_08242

open RankMetric

local instance instFactPrimeFiveMT : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-! ### 1. Main Theorem and Prime-Power Non-Vacuity -/

section MainResult

private lemma genGabidulinCode_four_le_of_four_le {F E ι : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
    {s k : ℕ} (hk4 : 4 ≤ k) :
    genGabidulinCode F E b s 4 ≤ genGabidulinCode F E b s k := by
  intro A hA
  obtain ⟨f, hf, rfl⟩ := mem_genGabidulinCode_iff.mp hA
  obtain ⟨a, rfl⟩ := mem_genGabidulinEndSubmodule_iff.mp hf
  let a' : Fin k → E := fun j ↦ if h : j.val < 4 then a ⟨j.val, h⟩ else 0
  refine mem_genGabidulinCode_iff.mpr
    ⟨genGabidulinEval F E s k a', mem_genGabidulinEndSubmodule_iff.mpr ⟨a', rfl⟩, congrArg _ ?_⟩
  ext x
  simp only [genGabidulinEval_apply]
  let e : Fin (4 + (k - 4)) ≃ Fin k := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have hzero : ∑ j : Fin (k - 4),
      a' (e (Fin.natAdd 4 j)) *
        x ^ (Fintype.card F ^ ((s * (e (Fin.natAdd 4 j)).val) % Module.finrank F E)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hge : ¬ (e (Fin.natAdd 4 j)).val < 4 := by
      change ¬ (4 + j.val < 4)
      omega
    simp [a', hge]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjlt : (e (Fin.castAdd (k - 4) j)).val < 4 := j.isLt
  have heval : (e (Fin.castAdd (k - 4) j)).val = j.val := rfl
  simp [a', heval]

private lemma eq_two_of_finrank_genGabidulinCode_eq_eight {F E ι : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4) [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F E) {s k : ℕ} (hs : Nat.Coprime s 4)
    (hfin : Module.finrank F (genGabidulinCode F E b s k) = 8) :
    k = 2 := by
  by_cases hk4 : k ≤ 4
  · have hmul := finrank_genGabidulinCode (F := F) (E := E) (b := b) (s := s) (k := k)
      (hdim ▸ hk4) (hdim ▸ hs)
    rw [hdim, hfin] at hmul
    omega
  · push Not at hk4
    have hle_code := genGabidulinCode_four_le_of_four_le b (s := s) hk4.le
    have h16 : Module.finrank F (genGabidulinCode F E b s 4) = 16 := by
      rw [finrank_genGabidulinCode (hdim ▸ le_rfl) (hdim ▸ hs), hdim]
    have hmono := Submodule.finrank_mono hle_code
    rw [h16, hfin] at hmono
    omega

/-- Every matrix code $C \le M_{\iota \times \iota}(F)$ square-linearly equivalent to a
generalized Gabidulin code `RankMetric.genGabidulinCode F E b s 2` with `[E : F] = 4` and
`Nat.Coprime s 4` has tensor rank `11` if `3 ≤ |F|`, tensor rank `12` if `|F| = 2`, and is never
minimum tensor rank (`RankMetric.IsMTR`). -/
theorem main_gabidulin_four_two {F E ι : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4)
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {s : ℕ} (hs : Nat.Coprime s 4)
    {C : Submodule F (Matrix ι ι F)}
    (heq : AreSquareLinearEquiv C (genGabidulinCode F E b s 2)) :
    (3 ≤ Fintype.card F → codeTensorRank C = 11) ∧
      (Fintype.card F = 2 → codeTensorRank C = 12) ∧
      ¬ IsMTR C := by
  have htrk_eq : codeTensorRank C = codeTensorRank (genGabidulinCode F E b s 2) :=
    codeTensorRank_eq_of_areSquareLinearEquiv heq
  have hmtr_iff : IsMTR C ↔ IsMTR (genGabidulinCode F E b s 2) := heq.isMTR_iff
  refine ⟨fun hq3 ↦ ?_, fun hq2 ↦ ?_, fun hmtr ↦ ?_⟩
  · rw [htrk_eq]
    have hcases : Fintype.card F = 3 ∨ Fintype.card F = 4 ∨ 5 ≤ Fintype.card F := by omega
    rcases hcases with h3 | h4 | h5
    · exact (table_row5_n4_k2_q3 hdim h3 b hs).1
    · exact (table_row6_n4_k2_q4 hdim h4 b hs).1
    · exact codeTensorRank_gabidulin_four_two_eq_eleven hdim h5 b hs
  · rw [htrk_eq]
    exact (table_row4_n4_k2_q2 hdim hq2 b hs).1
  · exact not_isMTR_gabidulin_four_two hdim b hs (hmtr_iff.mp hmtr)

/-- For any finite field $F$ of cardinality $q$, degree-four extension $E / F$, basis $b$ of $E$,
and $F$-linear code $C$ square-linearly equivalent to an $8$-dimensional generalized Gabidulin
code `RankMetric.genGabidulinCode F E b s k` ($\gcd(s, 4) = 1$), `RankMetric.codeTensorRank C = 11`
when $q \ge 3$, `RankMetric.codeTensorRank C = 12` when $q = 2$, and `¬ RankMetric.IsMTR C`. -/
theorem thm_main3 {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
    {s k : ℕ} (hs : Nat.Coprime s 4)
    (hfin : Module.finrank F (genGabidulinCode F E b s k) = 8)
    {C : Submodule F (Matrix ι ι F)}
    (heq : AreSquareLinearEquiv C (genGabidulinCode F E b s k)) :
    (3 ≤ Fintype.card F → codeTensorRank C = 11) ∧
      (Fintype.card F = 2 → codeTensorRank C = 12) ∧
      ¬ IsMTR C := by
  have hk2 : k = 2 := eq_two_of_finrank_genGabidulinCode_eq_eight hdim b hs hfin
  subst hk2
  exact main_gabidulin_four_two hdim b hs heq

/-- Dichotomy form of the main tensor-rank classification: over every finite field `F`, either
`|F| = 2` and `RankMetric.codeTensorRank C = 12`, or `3 ≤ |F|` and
`RankMetric.codeTensorRank C = 11`, and in every case `¬ RankMetric.IsMTR C`. -/
theorem thm_main3_dichotomy {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
    {s k : ℕ} (hs : Nat.Coprime s 4)
    (hfin : Module.finrank F (genGabidulinCode F E b s k) = 8)
    {C : Submodule F (Matrix ι ι F)}
    (heq : AreSquareLinearEquiv C (genGabidulinCode F E b s k)) :
    ((Fintype.card F = 2 ∧ codeTensorRank C = 12) ∨
      (3 ≤ Fintype.card F ∧ codeTensorRank C = 11)) ∧
      ¬ IsMTR C := by
  obtain ⟨h11, h12, hmtr⟩ := thm_main3 hdim b hs hfin heq
  have h1lt : 1 < Fintype.card F := Fintype.one_lt_card
  have hq : Fintype.card F = 2 ∨ 3 ≤ Fintype.card F := by omega
  rcases hq with h2 | h3
  · exact ⟨Or.inl ⟨h2, h12 h2⟩, hmtr⟩
  · exact ⟨Or.inr ⟨h3, h11 h3⟩, hmtr⟩

/-- Joint prime-power non-vacuity: for every prime power `q`, there exist a finite field `F` of
cardinality `q`, a degree-four extension `E / F`, an `F`-basis `b : Module.Basis (Fin 4) F E`, and
an 8-dimensional generalized Gabidulin code `C` satisfying every hypothesis and conclusion of
`thm_main3`. -/
theorem exists_thm_main3_witness {q : ℕ} (hq : IsPrimePow q) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F)
      (E : Type) (_ : Field E) (_ : Algebra F E)
      (b : Module.Basis (Fin 4) F E) (C : Submodule F (Matrix (Fin 4) (Fin 4) F)),
      Fintype.card F = q ∧
      Module.finrank F E = 4 ∧
      Module.finrank F (genGabidulinCode F E b 1 2) = 8 ∧
      AreSquareLinearEquiv C (genGabidulinCode F E b 1 2) ∧
      (3 ≤ q → codeTensorRank C = 11) ∧
      (q = 2 → codeTensorRank C = 12) ∧
      ¬ IsMTR C := by
  rw [isPrimePow_nat_iff] at hq
  rcases hq with ⟨p, m, hp, hm, hpm⟩
  have : Fact p.Prime := ⟨hp⟩
  let E : Type := GaloisField p (4 * m)
  let F : IntermediateField (ZMod p) E := IntermediateField.frobeniusPow (ZMod p) E m
  have : Finite (ZMod p) := Finite.of_fintype (ZMod p)
  have : Module.Finite (ZMod p) E := Module.finite_of_finrank_pos (by
    rw [GaloisField.finrank p (by positivity)]; positivity)
  have : Finite E := Module.finite_of_finite (ZMod p)
  have : Finite F := Subtype.finite
  let instFinF : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, IntermediateField.natCard_frobeniusPow,
      Nat.card_eq_fintype_card, ZMod.card]
    have hE_fin : Module.finrank (ZMod p) E = 4 * m :=
      GaloisField.finrank p (by positivity)
    rw [hE_fin, Nat.gcd_eq_left ⟨4, by ring⟩, hpm]
  have hdimF : Module.finrank (ZMod p) F = m := by
    refine IntermediateField.finrank_frobeniusPow_of_dvd ?_
    rw [GaloisField.finrank p (by positivity)]
    exact ⟨4, by ring⟩
  have hdimFE : Module.finrank F E = 4 := by
    have hmul := Module.finrank_mul_finrank (ZMod p) F E
    rw [hdimF, GaloisField.finrank p (by positivity)] at hmul
    nlinarith
  let b : Module.Basis (Fin 4) F E := (Module.finBasis F E).reindex (finCongr hdimFE)
  let C : Submodule F (Matrix (Fin 4) (Fin 4) F) := genGabidulinCode F E b 1 2
  have hfinC : Module.finrank F C = 8 := by
    rw [finrank_genGabidulinCode (by rw [hdimFE]; decide)
      (by rw [hdimFE]; exact Nat.coprime_one_left 4), hdimFE]
  have heq : AreSquareLinearEquiv C (genGabidulinCode F E b 1 2) :=
    AreSquareLinearEquiv.refl _
  obtain ⟨h11, h12, hmtr⟩ := thm_main3 hdimFE b (Nat.coprime_one_left 4) hfinC heq
  rw [hcardF] at h11 h12
  exact ⟨F, inferInstance, instFinF, E, inferInstance, inferInstance, b, C,
    hcardF, hdimFE, hfinC, heq, h11, h12, hmtr⟩

end MainResult

/-! ### 2. Section 3 (`main.tex:167–217`) 1:1 Recalls -/

section Section3Recalls

universe u

open PiTensorProduct

/-- **Proposition 3.1 (, `main.tex:167–174`)**: for a $3$-tensor
$X \in K^{\iota_0 \times \iota_1 \times \iota_2}$ with $\iota_1, \iota_2$ nonempty and $R \in
\mathbb{N}$,
$\mathrm{trk}(X) \le R$ if and only if $\mathrm{ss}_1(X)$ is contained in the span of $R$
rank-$1$ matrices, and $\mathrm{trk}(X) = R$ if and only if $R$ is the least such integer. -/
theorem prop_tenrank {K : Type*} [Field K] {ι₀ ι₁ ι₂ : Type u} [Fintype ι₀] [Fintype ι₁]
    [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂] {X : ι₀ → Matrix ι₁ ι₂ K} {R : ℕ} :
    (sliceTensorRank K X ≤ R ↔
      ∃ A : Fin R → Matrix ι₁ ι₂ K,
        (∀ r, (A r).rank = 1) ∧ firstSliceSpace K X ≤ Submodule.span K (Set.range A)) ∧
    (sliceTensorRank K X = R ↔
      IsLeast {R' : ℕ | ∃ A : Fin R' → Matrix ι₁ ι₂ K,
        (∀ r, (A r).rank = 1) ∧ firstSliceSpace K X ≤ Submodule.span K (Set.range A)} R) :=
  ⟨sliceTensorRank_le_iff_exists_rank_one_span, sliceTensorRank_eq_iff_isLeast_rank_one_span⟩

/-- **Theorem 3.2 (, `main.tex:179–182`, Kruskal's bound)**: if
$X \in K^{\iota_0 \times \iota_1 \times \iota_2}$ is $1$-nondegenerate and $\iota_0$ is nonempty,
then $\mathrm{trk}(X) \ge |\iota_0| +
  \min\{\mathrm{trk}(m_1(u, X)) : u \in K^{\iota_0} \setminus \{0\}\} - 1$. -/
theorem thm_kru {K : Type*} [Field K] {ι₀ ι₁ ι₂ : Type u} [Fintype ι₀] [Fintype ι₁]
    [Fintype ι₂] [Nonempty ι₀] {X : ι₀ → Matrix ι₁ ι₂ K} (hX : IsModeOneNondegenerate K X) :
    Fintype.card ι₀ +
      sInf {r : ℕ | ∃ u : ι₀ → K, u ≠ 0 ∧ sliceTensorRank K (modeOneContraction K u X) = r} -
        1 ≤ sliceTensorRank K X :=
  kruskal_modeOne_bound hX

/-- **Proposition 3.3 (, `main.tex:187–189`, rectangular equivalence)**:
rectangularly linearly equivalent matrix codes have equal tensor rank. -/
theorem prop_equiv_rect {F : Type*} [Field F] {m n : Type u} [Fintype m] [Fintype n]
    {C C' : Submodule F (Matrix m n F)} (h : AreRectLinearEquiv C C') :
    codeTensorRank C = codeTensorRank C' :=
  codeTensorRank_eq_of_areRectLinearEquiv h

/-- **Proposition 3.3 (, `main.tex:187–189`, square equivalence)**:
square-linearly equivalent square matrix codes have equal tensor rank. -/
theorem prop_equiv_square {F : Type*} [Field F] {n : Type u} [Fintype n]
    {C C' : Submodule F (Matrix n n F)} (h : AreSquareLinearEquiv C C') :
    codeTensorRank C = codeTensorRank C' :=
  codeTensorRank_eq_of_areSquareLinearEquiv h

/-- **Section 3 Kruskal bound for generalized Gabidulin codes (`main.tex:198–200`)**: for
$1 \le k \le n = [E : F]$ and $\gcd(s, n) = 1$,
$\mathrm{trk}(\mathcal{G}_{s,k}) \ge k n + (n - k) = (k + 1) n - k$. -/
theorem thm_gabidulin_kruskal_lower {F E ι : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {s k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Module.finrank F E)
    (hs : Nat.Coprime s (Module.finrank F E)) :
    k * Module.finrank F E + (Module.finrank F E - k) ≤
      codeTensorRank (genGabidulinCode F E b s k) :=
  kruskal_codeTensorRank_genGabidulinCode b hk1 hkn hs

/-- **Section 3 Byrne–Neri–Ravagnani–Sheekey upper bound (`main.tex:211–213`)**: when
$q \ge 2n - 2$, $\mathrm{trk}(\mathcal{G}_{s,k}) \le \min\{n^2, k(2n - 1)\}$ for every $k$
(fixing the typographical slip $\mathcal{G}_{1,s}$ at `main.tex:212`, where the $k = 1$ case also
holds via `RankMetric.codeTensorRank_genGabidulinCode_one_le`). -/
theorem thm_byrne_neri_upper {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) (s k : ℕ)
    (hq : 2 * Module.finrank F E - 2 ≤ Fintype.card F) :
    codeTensorRank (genGabidulinCode F E b s k) ≤
      min (Module.finrank F E ^ 2) (k * (2 * Module.finrank F E - 1)) :=
  codeTensorRank_genGabidulinCode_le b s k hq

/-- **Section 3 Byrne–Cotardo theorem (`main.tex:215–217`)**: for $n = [E : F] \ge 2$ and
$\gcd(s, n) = 1$, $\mathrm{trk}(\mathcal{G}_{s,n-1}) = n^2 - n + 1$ (valid over every finite
field $F$, including the $q \ge n$ regime stated at `main.tex:216`). -/
theorem thm_byrne_cotardo_sub_one {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {s : ℕ}
    (hn2 : 2 ≤ Module.finrank F E) (hs : Nat.Coprime s (Module.finrank F E)) :
    codeTensorRank (genGabidulinCode F E b s (Module.finrank F E - 1)) =
      Module.finrank F E ^ 2 - Module.finrank F E + 1 :=
  codeTensorRank_genGabidulinCode_sub_one b hn2 hs

end Section3Recalls

/-! ### 3. Compiling Counterexamples and Repairs -/

section ErrataCounterexamples

/-- Boundary counterexample at `(n, q) = (2, 2)` ($E = \mathbb{F}_{2^2}$, $F = \mathbb{F}_2$,
$s = 1$): the condition $q \le 2n - 2$ holds ($2 \le 2$), yet
`RankMetric.codeTensorRank C = 3 = 2n - 1`, refuting the strict lower bound $2n - 1 < \mathrm{trk}$.
-/
theorem erratum_line203_boundary_counterexample :
    let F := ZMod 2
    let E := GaloisField 2 2
    let b := Module.finBasis F E
    let C := genGabidulinCode F E b 1 1
    Module.finrank F E = 2 ∧
    Fintype.card F = 2 ∧
    Fintype.card F ≤ 2 * Module.finrank F E - 2 ∧
    Nat.Coprime 1 (Module.finrank F E) ∧
    codeTensorRank C = 2 * Module.finrank F E - 1 ∧
    ¬ (2 * Module.finrank F E - 1 < codeTensorRank C) := by
  let F := ZMod 2
  let E := GaloisField 2 2
  let b := Module.finBasis F E
  let C := genGabidulinCode F E b 1 1
  have hdim : Module.finrank F E = 2 := GaloisField.finrank 2 two_ne_zero
  have hcard : Fintype.card F = 2 := ZMod.card 2
  have htrk := (codeTensorRank_genGabidulinCode_galoisField_two_two_one).1
  refine ⟨hdim, hcard, ?_, ?_, ?_, ?_⟩
  · rw [hdim, hcard]
  · rw [hdim]; exact Nat.coprime_one_left 2
  · rw [htrk, hdim]
  · rw [htrk, hdim]; omega

private lemma frob_apply_mt {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (x : E) :
    FiniteField.frobeniusAlgHom F E x = x ^ Fintype.card F := by
  have h := TauCeti.FiniteField.frobeniusAlgHom_pow_apply (K := F) (A := E) 1 x
  rwa [pow_one, pow_one, Nat.card_eq_fintype_card] at h

private lemma frobPow_apply_mt {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (m : ℕ) (x : E) :
    ((FiniteField.frobeniusAlgHom F E) ^ m) x = x ^ (Fintype.card F ^ m) := by
  rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]

private lemma algebraMap_pow_card_pow_mt {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (c : F) (k : ℕ) :
    (algebraMap F E c) ^ (Fintype.card F ^ k) = algebraMap F E c := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, ← map_pow, FiniteField.pow_card]

private lemma pow_card_pow_four_mt {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) (x : E) :
    x ^ (Fintype.card F ^ 4) = x := by
  have _ : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  have _ : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = Fintype.card F ^ 4 := by
    simpa [Nat.card_eq_fintype_card, hdim] using Module.natCard_eq_pow_finrank (K := F) (V := E)
  rw [← hcard]
  exact FiniteField.pow_card x

private lemma not_mem_frob1_of_norm_param {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hdim : Module.finrank F E = 4) {Z : E}
    (hZ2 : Z ∉ IntermediateField.frobeniusPow F E 2)
    (hZnorm : Z ^ (Fintype.card F ^ 2 + 1) = 1) :
    let q := Fintype.card F
    let Y := 1 / Z ^ (q ^ 2 + q)
    Y ^ q ≠ Y ∧ Y ^ (q ^ 3) ≠ Y ^ (q ^ 2) := by
  set q := Fintype.card F with hq_def
  set Y : E := 1 / Z ^ (q ^ 2 + q)
  have hZ0 : Z ≠ 0 := (not_mem_frobeniusPow_two_orbit hdim hZ2).1
  have hYq : Y ^ q ≠ Y := by
    intro hfix
    have hZinv : Z ^ (q ^ 2) = Z⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      simpa [pow_add, pow_one] using hZnorm
    have hY_alt : Y = 1 / (Z⁻¹ * Z ^ q) := by
      dsimp only [Y]
      rw [pow_add, hZinv]
    have hpow_q : (Z⁻¹ * Z ^ q) ^ q = Z⁻¹ * Z ^ q := by
      have h1 : (1 / (Z⁻¹ * Z ^ q)) ^ q = 1 / (Z⁻¹ * Z ^ q) := by
        simpa only [← hY_alt] using hfix
      rw [one_div, inv_pow, inv_inj] at h1
      exact h1
    rw [mul_pow, ← pow_mul, ← sq, hZinv] at hpow_q
    have hZ2q : Z ^ (2 * q) = 1 := by
      have hmul : (Z ^ q)⁻¹ * Z⁻¹ = Z⁻¹ * Z ^ q := by
        simpa only [inv_pow] using hpow_q
      have hZqn : Z ^ q ≠ 0 := pow_ne_zero q hZ0
      have h1 : (Z ^ q)⁻¹ * Z⁻¹ * Z * Z ^ q = Z⁻¹ * Z ^ q * Z * Z ^ q :=
        congrArg (fun t ↦ t * Z * Z ^ q) hmul
      have h2 : (1 : E) = Z ^ (2 * q) := by
        have hz2 : Z ^ (2 * q) = Z ^ q * Z ^ q := by rw [two_mul, pow_add]
        calc (1 : E) = (Z ^ q)⁻¹ * Z⁻¹ * Z * Z ^ q := by field_simp [hZ0, hZqn]
          _ = Z⁻¹ * Z ^ q * Z * Z ^ q := h1
          _ = Z ^ q * Z ^ q := by field_simp [hZ0]
          _ = Z ^ (2 * q) := hz2.symm
      exact h2.symm
    have hZsq : Z ^ 2 = 1 := by
      have hpow3 := congrArg (fun t : E ↦ t ^ (q ^ 3)) hZ2q
      rw [one_pow, ← pow_mul, show 2 * q * q ^ 3 = 2 * q ^ 4 by ring, pow_mul, hq_def,
        pow_card_pow_four_mt hdim] at hpow3
      exact hpow3
    have hZq2 : Z ^ (q ^ 2) = Z := by
      by_cases hodd : Odd (q ^ 2)
      · rcases hodd with ⟨k, hk⟩
        rw [hk, pow_add, pow_one, pow_mul, hZsq, one_pow, one_mul]
      · rw [Nat.not_odd_iff_even] at hodd
        obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hodd
        have hz4 : Z ^ (q ^ 2) = 1 := by rw [hk, pow_mul, hZsq, one_pow]
        have hz1 : Z = 1 := inv_eq_one.mp (hZinv.symm.trans hz4)
        rw [hz1, one_pow]
    exact hZ2 (IntermediateField.mem_frobeniusPow.mpr
      (by simpa [Nat.card_eq_fintype_card, ← hq_def] using hZq2))
  have hY32 : Y ^ (q ^ 3) ≠ Y ^ (q ^ 2) := by
    intro h32
    apply hYq
    apply (FiniteField.frobeniusAlgHom F E).injective
    apply (FiniteField.frobeniusAlgHom F E).injective
    change FiniteField.frobeniusAlgHom F E (FiniteField.frobeniusAlgHom F E (Y ^ q)) =
      FiniteField.frobeniusAlgHom F E (FiniteField.frobeniusAlgHom F E Y)
    rw [frob_apply_mt, frob_apply_mt, frob_apply_mt, frob_apply_mt, ← pow_mul, ← pow_mul,
      ← pow_mul, ← hq_def, show q * (q * q) = q ^ 3 by ring, show q * q = q ^ 2 by ring]
    exact h32
  exact ⟨hYq, hY32⟩

private lemma stepOneTraceEnd_unit_eq_frobCoeffEval_mt {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4) (Y Z : E) (l : F) :
    stepOneTraceEnd F Z 1 Y 1 l =
      frobCoeffEval F E fun i ↦
        let q := Fintype.card F
        let D := stepOneD F Y Z l
        let N := stepOneN F Y Z l
        ![D ^ (q ^ 2 + q + 1) / N ^ (q + 1),
          D ^ (q ^ 2 + q) / N ^ q,
          D ^ (q ^ 2),
          N ^ (q ^ 2)] (finCongr hdim i) := by
  ext x
  rw [stepOneTraceEnd_apply, frobCoeffEval_apply]
  have hsum : ∀ f : Fin (Module.finrank F E) → E,
      ∑ i : Fin (Module.finrank F E), f i =
        f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
    intro f
    rw [← Equiv.sum_comp (finCongr hdim).symm f, Fin.sum_univ_four]
    rfl
  rw [hsum]
  simp [finCongr_apply, pow_zero, pow_one, add_assoc]

private lemma stepOneD_pow_sq_mt {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) (Y Z : E) (l : F) :
    stepOneD F Y Z l ^ (Fintype.card F ^ 2) =
      algebraMap F E l * Z * Y ^ (Fintype.card F ^ 2) + 1 := by
  rw [stepOneD_apply, ← frobPow_apply_mt (F := F) 2, map_add, map_one, map_mul, map_mul,
    frobPow_apply_mt, frobPow_apply_mt, frobPow_apply_mt, algebraMap_pow_card_pow_mt _ 2,
    ← pow_mul, show Fintype.card F ^ 2 * Fintype.card F ^ 2 = Fintype.card F ^ 4 by ring,
    pow_card_pow_four_mt hdim]

private lemma stepOneN_pow_sq_mt {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) (Y Z : E) (l : F) :
    stepOneN F Y Z l ^ (Fintype.card F ^ 2) =
      algebraMap F E l * Z * Y ^ (Fintype.card F ^ 3) + 1 := by
  rw [stepOneN_apply, ← frobPow_apply_mt (F := F) 2, map_add, map_one, map_mul, map_mul,
    frobPow_apply_mt, frobPow_apply_mt, frobPow_apply_mt, algebraMap_pow_card_pow_mt _ 2,
    ← pow_mul, show Fintype.card F ^ 2 * Fintype.card F ^ 2 = Fintype.card F ^ 4 by ring,
    pow_card_pow_four_mt hdim, ← pow_mul,
    show Fintype.card F * Fintype.card F ^ 2 = Fintype.card F ^ 3 by ring]

/-- For any finite field $F$ with $|F| \ge 5$ and degree-four extension $E / F$, there exist
parameters `(Z, Y, lam, β)` satisfying $Z \notin \mathbb{F}_{q^2}$, $Z^{q^2 + 1} = 1$,
$Y = 1 / Z^{q^2 + q}$, $\lambda \ne 0$, and $\beta^{q - 1} = N(\lambda) / D(\lambda)$ such that
defining $\alpha$ without dividing by $\beta$ fails both the norm-product identity
$\alpha \beta = D^{q^2 + q + 1} / N^{q + 1}$ and membership of `traceRankOneEnd F E α β` in
$\mathcal{G}_{1,2} \sqcup \langle F_0, F_1 \rangle_F$, whereas dividing by $\beta$ restores
both. -/
theorem erratum_sec42_printed_alpha_failure {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4) (hq5 : 5 ≤ Fintype.card F) :
    ∃ (Z Y β : E) (lam : F),
      Z ∉ IntermediateField.frobeniusPow F E 2 ∧
      Z ^ (Fintype.card F ^ 2 + 1) = 1 ∧
      Y = 1 / Z ^ (Fintype.card F ^ 2 + Fintype.card F) ∧
      lam ≠ 0 ∧
      β ≠ 0 ∧
      β ^ (Fintype.card F - 1) = stepOneN F Y Z lam / stepOneD F Y Z lam ∧
      let q := Fintype.card F
      let D := stepOneD F Y Z lam
      let N := stepOneN F Y Z lam
      let αPrinted := D ^ (q ^ 2 + q + 1) / N ^ (q + 1)
      let αRepaired := αPrinted / β
      (αPrinted * β ≠ D ^ (q ^ 2 + q + 1) / N ^ (q + 1) ∧
        traceRankOneEnd F E αPrinted β ∉
          genGabidulinEndSubmodule F E 1 2 ⊔
            Submodule.span F {traceRankOneEnd F E 1 1, traceRankOneEnd F E Z Y}) ∧
      (αRepaired * β = D ^ (q ^ 2 + q + 1) / N ^ (q + 1) ∧
        traceRankOneEnd F E αRepaired β = stepOneTraceEnd F Z 1 Y 1 lam ∧
        traceRankOneEnd F E αRepaired β ∈
          genGabidulinEndSubmodule F E 1 2 ⊔
            Submodule.span F {traceRankOneEnd F E 1 1, traceRankOneEnd F E Z Y}) := by
  have _ : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  have _ : Finite E := Module.finite_of_finite F
  obtain ⟨lamVec, _, hlam_ne⟩ := exists_four_distinct_units_of_card_ge_five hq5
  obtain ⟨Z, hZ2, hZnorm, _⟩ := exists_norm_sq_add_one_good_of_card_ge_five hdim hq5
  set q := Fintype.card F with hq_def
  set l : F := lamVec 0
  have hl0 : l ≠ 0 := hlam_ne 0
  set Y : E := 1 / Z ^ (q ^ 2 + q)
  have hZ0 : Z ≠ 0 := (not_mem_frobeniusPow_two_orbit hdim hZ2).1
  have hR3 : ∃ ρ : Fˣ, Y = algebraMap F E (ρ : F) / Z ^ (q ^ 2 + q) := ⟨1, by simp [Y]⟩
  have hN0 : stepOneN F Y Z l ≠ 0 := stepOneN_ne_zero_of_R3 hdim l hZ2 hR3
  have hD0 : stepOneD F Y Z l ≠ 0 := stepOneD_ne_zero_of_R3 hdim l hZ2 hR3
  have hnorm : Algebra.norm F (stepOneN F Y Z l / stepOneD F Y Z l) = 1 :=
    norm_stepOneN_div_stepOneD_eq_one hdim l hZ2 hZnorm rfl
  obtain ⟨βu, hβ_pow⟩ :=
    (FiniteField.norm_eq_one_iff_exists_units_pow_natCard_sub_one (K := F) (L := E) _).mp hnorm
  rw [Nat.card_eq_fintype_card, ← hq_def] at hβ_pow
  set β : E := (βu : E)
  have hβ0 : β ≠ 0 := βu.ne_zero
  set D : E := stepOneD F Y Z l
  set N : E := stepOneN F Y Z l
  obtain ⟨hYq, hY32⟩ := not_mem_frob1_of_norm_param hdim hZ2 hZnorm
  have hND_ne : N ≠ D := by
    intro hND
    have hdiff : N - D = algebraMap F E l * Z ^ (q ^ 2) * (Y ^ q - Y) := by
      dsimp only [N, D]
      rw [stepOneN_apply, stepOneD_apply, ← hq_def]
      ring
    rw [hND, sub_self] at hdiff
    have hlE : algebraMap F E l ≠ 0 := (map_ne_zero (algebraMap F E)).mpr hl0
    have h0 := (mul_eq_zero.mp hdiff.symm).resolve_left (mul_ne_zero hlE (pow_ne_zero _ hZ0))
    exact hYq (sub_eq_zero.mp h0)
  have hβpow_ne1 : β ^ (q - 1) ≠ 1 := by
    rw [hβ_pow, ne_eq, div_eq_one_iff_eq hD0]
    exact hND_ne
  have hβ_ne1 : β ≠ 1 := fun h1 ↦ hβpow_ne1 (by rw [h1, one_pow])
  set αPrinted : E := D ^ (q ^ 2 + q + 1) / N ^ (q + 1)
  set αRepaired : E := αPrinted / β
  have hαP0 : αPrinted ≠ 0 := div_ne_zero (pow_ne_zero _ hD0) (pow_ne_zero _ hN0)
  have hcond_fail : αPrinted * β ≠ D ^ (q ^ 2 + q + 1) / N ^ (q + 1) := by
    intro heq
    have heq' : αPrinted * β = αPrinted * 1 := by simpa only [mul_one] using heq
    exact hβ_ne1 (mul_left_cancel₀ hαP0 heq')
  have hmem_fail : traceRankOneEnd F E αPrinted β ∉
      genGabidulinEndSubmodule F E 1 2 ⊔
        Submodule.span F {traceRankOneEnd F E 1 1, traceRankOneEnd F E Z Y} := by
    intro hmem
    rcases Submodule.mem_sup.mp hmem with ⟨g, hg, h, hh, hsum⟩
    rcases Submodule.mem_span_pair.mp hh with ⟨c₀, c₁, rfl⟩
    have hg_zero : ∀ i : Fin (Module.finrank F E), i.val = 2 ∨ i.val = 3 →
        (frobCoeffEquiv F E).symm g i = 0 := by
      intro i hi
      refine (mem_genGabidulinEndSubmodule_iff_frobCoeff
        (by omega) (by rw [hdim]; decide)).mp hg i fun j hmod ↦ ?_
      have hj : j.val = 0 ∨ j.val = 1 := by omega
      rcases hi with hi2 | hi3 <;> rcases hj with hj0 | hj1 <;>
        (conv at hmod => lhs; rw [hdim]) <;> omega
    have hcoeff2 : algebraMap F E c₀ + algebraMap F E c₁ * Z * Y ^ (q ^ 2) =
        αPrinted * β ^ (q ^ 2) := by
      have hcon := congrArg (fun f ↦ (frobCoeffEquiv F E).symm f ⟨2, by omega⟩) hsum
      rw [map_add, map_add, map_smul, map_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, frobCoeffEquiv_symm_traceRankOneEnd, frobCoeffEquiv_symm_traceRankOneEnd,
        frobCoeffEquiv_symm_traceRankOneEnd, hg_zero ⟨2, by omega⟩ (Or.inl rfl), zero_add,
        one_pow, mul_one, Algebra.smul_def, Algebra.smul_def, mul_one] at hcon
      simpa only [mul_assoc, ← hq_def] using hcon
    have hcoeff3 : algebraMap F E c₀ + algebraMap F E c₁ * Z * Y ^ (q ^ 3) =
        αPrinted * β ^ (q ^ 3) := by
      have hcon := congrArg (fun f ↦ (frobCoeffEquiv F E).symm f ⟨3, by omega⟩) hsum
      rw [map_add, map_add, map_smul, map_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, frobCoeffEquiv_symm_traceRankOneEnd, frobCoeffEquiv_symm_traceRankOneEnd,
        frobCoeffEquiv_symm_traceRankOneEnd, hg_zero ⟨3, by omega⟩ (Or.inr rfl), zero_add,
        one_pow, mul_one, Algebra.smul_def, Algebra.smul_def, mul_one] at hcon
      simpa only [mul_assoc, ← hq_def] using hcon
    have hq1 : 1 ≤ q := Fintype.card_pos
    have hαβq2 : αPrinted * β ^ (q ^ 2) = β * D ^ (q ^ 2) := by
      have hq2_1 : q ^ 2 = 1 + (q - 1) * (q + 1) := by zify [hq1]; ring
      have hβq2 : β ^ (q ^ 2) = β * (β ^ (q - 1)) ^ (q + 1) := by
        conv_lhs => rw [hq2_1, pow_add, pow_one, pow_mul]
      have hD_pow : D ^ (q ^ 2 + q + 1) = D ^ (q ^ 2) * D ^ (q + 1) := by
        rw [show q ^ 2 + q + 1 = q ^ 2 + (q + 1) by ring, pow_add]
      rw [hβq2, hβ_pow, div_pow]
      dsimp only [αPrinted]
      rw [hD_pow]
      field_simp [pow_ne_zero (q + 1) hD0, pow_ne_zero (q + 1) hN0]
    have hαβq3 : αPrinted * β ^ (q ^ 3) = β * N ^ (q ^ 2) := by
      have hq3_1 : q ^ 3 = 1 + (q - 1) * (q ^ 2 + q + 1) := by zify [hq1]; ring
      have hβq3 : β ^ (q ^ 3) = β * (β ^ (q - 1)) ^ (q ^ 2 + q + 1) := by
        conv_lhs => rw [hq3_1, pow_add, pow_one, pow_mul]
      have hN_pow : N ^ (q ^ 2 + q + 1) = N ^ (q ^ 2) * N ^ (q + 1) := by
        rw [show q ^ 2 + q + 1 = q ^ 2 + (q + 1) by ring, pow_add]
      rw [hβq3, hβ_pow, div_pow]
      dsimp only [αPrinted]
      rw [hN_pow]
      field_simp [pow_ne_zero (q ^ 2 + q + 1) hD0, pow_ne_zero (q + 1) hN0]
    have hD2 : D ^ (q ^ 2) = algebraMap F E l * Z * Y ^ (q ^ 2) + 1 := by
      simpa only [← hq_def] using stepOneD_pow_sq_mt hdim Y Z l
    have hN2 : N ^ (q ^ 2) = algebraMap F E l * Z * Y ^ (q ^ 3) + 1 := by
      simpa only [← hq_def] using stepOneN_pow_sq_mt hdim Y Z l
    rw [hαβq2] at hcoeff2
    rw [hαβq3] at hcoeff3
    have hcomb : N ^ (q ^ 2) * (algebraMap F E c₀ + algebraMap F E c₁ * Z * Y ^ (q ^ 2)) -
        D ^ (q ^ 2) * (algebraMap F E c₀ + algebraMap F E c₁ * Z * Y ^ (q ^ 3)) = 0 := by
      rw [hcoeff2, hcoeff3]; ring
    rw [hD2, hN2] at hcomb
    have hfact : (algebraMap F E l * algebraMap F E c₀ - algebraMap F E c₁) *
        Z * (Y ^ (q ^ 3) - Y ^ (q ^ 2)) = 0 := by
      linear_combination hcomb
    have hc1_eq : algebraMap F E c₁ = algebraMap F E l * algebraMap F E c₀ := by
      have hne : Z * (Y ^ (q ^ 3) - Y ^ (q ^ 2)) ≠ 0 :=
        mul_ne_zero hZ0 (sub_ne_zero.mpr hY32)
      have hzero : algebraMap F E l * algebraMap F E c₀ - algebraMap F E c₁ = 0 := by
        apply mul_right_cancel₀ hne
        simpa [mul_assoc] using hfact
      exact (sub_eq_zero.mp hzero).symm
    rw [hc1_eq] at hcoeff2
    have hβD : β * D ^ (q ^ 2) = algebraMap F E c₀ * D ^ (q ^ 2) := by
      rw [hD2]
      rw [hD2] at hcoeff2
      linear_combination -hcoeff2
    have hβ_eq : β = algebraMap F E c₀ := mul_right_cancel₀ (pow_ne_zero _ hD0) hβD
    have hc0_ne : c₀ ≠ 0 := fun hc0 ↦ hβ0 (by rw [hβ_eq, hc0, map_zero])
    apply hβpow_ne1
    rw [hβ_eq, ← map_pow, FiniteField.pow_card_sub_one_eq_one c₀ hc0_ne, map_one]
  have hcond_ok : αRepaired * β = D ^ (q ^ 2 + q + 1) / N ^ (q + 1) := by
    dsimp only [αRepaired, αPrinted]
    exact div_mul_cancel₀ _ hβ0
  have hrep_eq : traceRankOneEnd F E αRepaired β = stepOneTraceEnd F Z 1 Y 1 l := by
    apply (frobCoeffEquiv F E).symm.injective
    ext i
    rw [frobCoeffEquiv_symm_traceRankOneEnd, stepOneTraceEnd_unit_eq_frobCoeffEval_mt hdim,
      ← frobCoeffEquiv_apply, LinearEquiv.symm_apply_apply]
    have hq1 : 1 ≤ q := Fintype.card_pos
    have hi_lt : i.val < 4 := hdim ▸ i.isLt
    have hi0123 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases hi0123 with hi | hi | hi | hi
    · have hc : finCongr hdim i = 0 := Fin.ext hi
      rw [hi, hc, pow_zero, pow_one, hcond_ok]; rfl
    · have hc : finCongr hdim i = 1 := Fin.ext hi
      have hβq : β ^ q = β * β ^ (q - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hq1, pow_add, pow_one, mul_comm]
      have hD_pow : D ^ (q ^ 2 + q + 1) = D ^ (q ^ 2 + q) * D := by rw [pow_add, pow_one]
      have hN_pow : N ^ (q + 1) = N ^ q * N := by rw [pow_add, pow_one]
      rw [hi, hc, pow_one, ← hq_def, hβq, ← mul_assoc, hcond_ok, hβ_pow, hD_pow, hN_pow]
      change (D ^ (q ^ 2 + q) * D / (N ^ q * N)) * (N / D) = D ^ (q ^ 2 + q) / N ^ q
      field_simp [hD0, pow_ne_zero q hN0]
    · have hc : finCongr hdim i = 2 := Fin.ext hi
      have hq2_1 : q ^ 2 = 1 + (q - 1) * (q + 1) := by zify [hq1]; ring
      have hβq2 : β ^ (q ^ 2) = β * (β ^ (q - 1)) ^ (q + 1) := by
        conv_lhs => rw [hq2_1, pow_add, pow_one, pow_mul]
      have hD_pow : D ^ (q ^ 2 + q + 1) = D ^ (q ^ 2) * D ^ (q + 1) := by
        rw [show q ^ 2 + q + 1 = q ^ 2 + (q + 1) by ring, pow_add]
      rw [hi, hc, ← hq_def, hβq2, ← mul_assoc, hcond_ok, hβ_pow, div_pow, hD_pow]
      change (D ^ (q ^ 2) * D ^ (q + 1) / N ^ (q + 1)) * (N ^ (q + 1) / D ^ (q + 1)) = D ^ (q ^ 2)
      field_simp [pow_ne_zero (q + 1) hD0, pow_ne_zero (q + 1) hN0]
    · have hc : finCongr hdim i = 3 := Fin.ext hi
      have hq3_1 : q ^ 3 = 1 + (q - 1) * (q ^ 2 + q + 1) := by zify [hq1]; ring
      have hβq3 : β ^ (q ^ 3) = β * (β ^ (q - 1)) ^ (q ^ 2 + q + 1) := by
        conv_lhs => rw [hq3_1, pow_add, pow_one, pow_mul]
      have hN_pow : N ^ (q ^ 2 + q + 1) = N ^ (q ^ 2) * N ^ (q + 1) := by
        rw [show q ^ 2 + q + 1 = q ^ 2 + (q + 1) by ring, pow_add]
      rw [hi, hc, ← hq_def, hβq3, ← mul_assoc, hcond_ok, hβ_pow, div_pow, hN_pow]
      change (D ^ (q ^ 2 + q + 1) / N ^ (q + 1)) *
          (N ^ (q ^ 2) * N ^ (q + 1) / D ^ (q ^ 2 + q + 1)) = N ^ (q ^ 2)
      field_simp [pow_ne_zero (q ^ 2 + q + 1) hD0, pow_ne_zero (q + 1) hN0,
        pow_ne_zero (q ^ 2) hN0]
  have hmem_ok : traceRankOneEnd F E αRepaired β ∈
      genGabidulinEndSubmodule F E 1 2 ⊔
        Submodule.span F {traceRankOneEnd F E 1 1, traceRankOneEnd F E Z Y} := by
    rw [hrep_eq]
    let g := stepOneTraceEnd F Z 1 Y 1 l -
      (l • traceRankOneEnd F E Z Y + traceRankOneEnd F E 1 1)
    have hg : g ∈ genGabidulinEndSubmodule F E 1 2 := by
      rw [mem_genGabidulinEndSubmodule_iff_frobCoeff (by omega) (by rw [hdim]; decide)]
      intro i hi
      have hi_lt : i.val < 4 := hdim ▸ i.isLt
      have hi23 : i.val = 2 ∨ i.val = 3 := by
        have h0 := hi ⟨0, by decide⟩
        have h1 := hi ⟨1, by decide⟩
        simp only [one_mul, hdim] at h0 h1
        omega
      dsimp only [g]
      rw [map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        frobCoeffEquiv_symm_traceRankOneEnd, frobCoeffEquiv_symm_traceRankOneEnd,
        Algebra.smul_def, one_pow, mul_one, stepOneTraceEnd_unit_eq_frobCoeffEval_mt hdim,
        ← frobCoeffEquiv_apply, LinearEquiv.symm_apply_apply]
      rcases hi23 with h2 | h3
      · have hc : finCongr hdim i = 2 := Fin.ext h2
        have hD2 : D ^ (q ^ 2) = algebraMap F E l * Z * Y ^ (q ^ 2) + 1 := by
          simpa only [← hq_def] using stepOneD_pow_sq_mt hdim Y Z l
        rw [h2, hc]
        change D ^ (q ^ 2) - (algebraMap F E l * (Z * Y ^ (q ^ 2)) + 1) = 0
        rw [hD2]; ring
      · have hc : finCongr hdim i = 3 := Fin.ext h3
        have hN2 : N ^ (q ^ 2) = algebraMap F E l * Z * Y ^ (q ^ 3) + 1 := by
          simpa only [← hq_def] using stepOneN_pow_sq_mt hdim Y Z l
        rw [h3, hc]
        change N ^ (q ^ 2) - (algebraMap F E l * (Z * Y ^ (q ^ 3)) + 1) = 0
        rw [hN2]; ring
    have hs_mem : l • traceRankOneEnd F E Z Y + traceRankOneEnd F E 1 1 ∈
        Submodule.span F {traceRankOneEnd F E 1 1, traceRankOneEnd F E Z Y} :=
      Submodule.add_mem _
        (Submodule.smul_mem _ l (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
        (Submodule.subset_span (Set.mem_insert _ _))
    have hsplit : stepOneTraceEnd F Z 1 Y 1 l =
        g + (l • traceRankOneEnd F E Z Y + traceRankOneEnd F E 1 1) := by
      dsimp only [g]; abel
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hg) (Submodule.mem_sup_right hs_mem)
  exact ⟨Z, Y, β, l, hZ2, hZnorm, rfl, hl0, hβ0, hq_def ▸ hβ_pow,
    ⟨hcond_fail, hmem_fail⟩, ⟨hcond_ok, hrep_eq, hmem_ok⟩⟩

/-- Concrete counterexample on `(ZMod 5, E5_4)` witnessing the Section 4.2 omission of $1/\beta_i$:
there exist parameters `(Z, Y, lam, β)` satisfying all hypotheses of the construction for which
setting $\alpha = D(\lambda)^{q^2+q+1} / N(\lambda)^{q+1}$ fails both
$\alpha \beta = D(\lambda)^{q^2+q+1} / N(\lambda)^{q+1}$ and membership of `traceRankOneEnd` in
$\mathcal{G}_{1,2} \sqcup \langle F_0, F_1 \rangle_{\mathbb{F}_5}$, while dividing by $\beta$
restores both. -/
theorem erratum_sec42_printed_alpha_counterexample_E5_4 :
    ∃ (Z Y β : E5_4) (lam : ZMod 5),
      Z ∉ IntermediateField.frobeniusPow (ZMod 5) E5_4 2 ∧
      Z ^ (5 ^ 2 + 1) = 1 ∧
      Y = 1 / Z ^ (5 ^ 2 + 5) ∧
      lam ≠ 0 ∧
      β ≠ 0 ∧
      β ^ (5 - 1) = stepOneN (ZMod 5) Y Z lam / stepOneD (ZMod 5) Y Z lam ∧
      let D := stepOneD (ZMod 5) Y Z lam
      let N := stepOneN (ZMod 5) Y Z lam
      let αPrinted := D ^ (5 ^ 2 + 5 + 1) / N ^ (5 + 1)
      let αRepaired := αPrinted / β
      (αPrinted * β ≠ D ^ (5 ^ 2 + 5 + 1) / N ^ (5 + 1) ∧
        traceRankOneEnd (ZMod 5) E5_4 αPrinted β ∉
          genGabidulinEndSubmodule (ZMod 5) E5_4 1 2 ⊔
            Submodule.span (ZMod 5)
              {traceRankOneEnd (ZMod 5) E5_4 1 1, traceRankOneEnd (ZMod 5) E5_4 Z Y}) ∧
      (αRepaired * β = D ^ (5 ^ 2 + 5 + 1) / N ^ (5 + 1) ∧
        traceRankOneEnd (ZMod 5) E5_4 αRepaired β = stepOneTraceEnd (ZMod 5) Z 1 Y 1 lam ∧
        traceRankOneEnd (ZMod 5) E5_4 αRepaired β ∈
          genGabidulinEndSubmodule (ZMod 5) E5_4 1 2 ⊔
            Submodule.span (ZMod 5)
              {traceRankOneEnd (ZMod 5) E5_4 1 1, traceRankOneEnd (ZMod 5) E5_4 Z Y}) := by
  obtain ⟨Z, Y, β, lam, hZ2, hZnorm, hY, hlam, hβ, hβpow, h1, h2⟩ :=
    erratum_sec42_printed_alpha_failure finrank_E5_4 (by rw [ZMod.card 5])
  rw [ZMod.card 5] at hZnorm hY hβpow h1 h2
  exact ⟨Z, Y, β, lam, hZ2, hZnorm, hY, hlam, hβ, hβpow, h1, h2⟩

end ErrataCounterexamples

end Papers.arxiv_2201_08242
