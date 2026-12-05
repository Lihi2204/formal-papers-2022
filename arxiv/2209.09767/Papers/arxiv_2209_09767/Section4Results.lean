module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Adriaensen, Simeon Ball, "On additive
   MDS codes with linear projections", arXiv:2209.09767, https://arxiv.org/abs/2209.09767, DOI:
   https://doi.org/10.1016/j.ffa.2023.102255. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09767.Geometry

import PaperLib.LinearAlgebra.Projectivization.DesarguesianSpreadExtension
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Section 4 Classification Results (Geometric and Coding-Theoretic Translations)

Formalization of Results 4.2–4.6 of Sam Adriaensen and Simeon Ball, *"On additive MDS codes with
linear projections"* (`arXiv:2209.09767`), combining the spread-extension theorems
(`result_4_2`, `result_4_3`) and the line-pseudo-arc spread-extension theorems
(`result_4_4`, `result_4_4_of_odd`, `exists_counterexample_result_4_4_card_four`) in
`PaperLib.LinearAlgebra.Projectivization.DesarguesianSpreadExtension` (proved strictly under
standard Lean axioms) with the coding-theoretic translations established in `Geometry.lean`:

* `result_4_2`: Penttila–Van de Voorde odd-characteristic pseudo-arc spread extension
  (`main.tex:531-534`, with the strict size bound `A.ncard < Fintype.card ι` matching Penttila
  and Van de Voorde, *Finite Fields Appl.* 22 (2013), Theorem 3.1, rather than the informal
  non-strict phrasing `"at least"` in `main.tex`).
* `result_4_3`: Rottey–Van de Voorde–Thas even-characteristic pseudo-oval spread extension
  (`main.tex:538-541`).
* `result_4_4`, `result_4_4_of_odd`, `exists_counterexample_result_4_4_card_four`:
  Ball–Gamboa–Lavrauw pseudo-arc of lines spread extension (`main.tex:546-549`), proved strictly
  under standard Lean axioms with the sharp threshold `Nat.card F + k < Fintype.card ι` in
  general (and `Nat.card F + k ≤ Fintype.card ι` for odd `Nat.card F`), together with the
  explicit `|F| = 4`, `k = 3`, `|ι| = 7` sharpness counterexample showing that the boundary
  `Nat.card F + k = Fintype.card ι` fails in even characteristic.
* `result_4_5_part1`, `result_4_5_part2`: Coding-theoretic translations of Results 4.2 and 4.3
  (`main.tex:553-561`; `result_4_5_part1` likewise uses the strict bound
  `A.ncard < Fintype.card ι` of Penttila–Van de Voorde 2013, Theorem 3.1).
* `result_4_6`, `result_4_6_of_odd`: Coding-theoretic translations of Result 4.4
  (`ResGamboaCodes`, `main.tex:563-568`), proved strictly under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2209_09767

section Section4ExternalResults

/-- **Result 4.2** (`main.tex:531-534`, Penttila–Van de Voorde): a pseudo-arc `π` of
`(h - 1)`-spaces in `PG(3h - 1, q)` (`q` odd) of cardinality strictly exceeding the size of every
planar arc in `PG(2, q^h)` not contained in a nondegenerate conic, whose projection from some
element lies in a Desarguesian spread, is itself contained in a Desarguesian spread.

Note: `main.tex:532` informally states "at least"; the published theorem (Penttila–Van de Voorde,
*Finite Fields Appl.* 22 (2013), Theorem 3.1) requires the strict bound `A.ncard < Fintype.card ι`
so that every `|ι|`-arc in `PG(2, q^h)` lies in a conic. -/
theorem result_4_2
    {F E V ι : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Fintype ι]
    (hodd : Odd (Nat.card F))
    {π : ι → Submodule F V}
    (hπ : IsPseudoArc (Module.finrank F E) 3 π)
    (hsize : ∀ A : Set (Projectivization E (Fin 3 → E)), Projectivization.IsPlanarArc A →
      (∀ Q : QuadraticForm E (Fin 3 → E), Q.Nondegenerate →
        ¬ A ⊆ Projectivization.projectiveQuadric Q) → A.ncard < Fintype.card ι)
    (hproj : ∃ i : ι, ∃ S' : Set (Submodule F (V ⧸ π i)),
      IsDesarguesianSpread E 2 S' ∧ Set.range (projSystemProj π i) ⊆ S') :
    ∃ S : Set (Submodule F V), IsDesarguesianSpread E 3 S ∧ Set.range π ⊆ S :=
  PaperLib.Projectivization.subsetDesarguesianSpread_iff.mp <|
    PaperLib.Projectivization.penttila_van_de_voorde_pseudoArc_spread hodd hπ
      (PaperLib.Projectivization.exceedsNonConicPlanarArcCard_iff.mpr hsize)
      (hproj.elim fun i hi ↦
        ⟨i, PaperLib.Projectivization.subsetDesarguesianSpread_iff.mpr hi⟩)

/-- **Result 4.3** (`main.tex:538-541`, Rottey–Van de Voorde and Thas): a pseudo-oval `π` in
`PG(3h - 1, q)` with `q > 2` even and `h` prime, all of whose projections lie in Desarguesian
spreads, is itself contained in a Desarguesian spread. -/
theorem result_4_3
    {F E V ι : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Fintype ι]
    (heven : Even (Nat.card F)) (hq : 2 < Nat.card F)
    (hprime : Nat.Prime (Module.finrank F E))
    {π : ι → Submodule F V}
    (hπ : IsPseudoOval (Module.finrank F E) π)
    (hproj : ∀ i : ι, ∃ S' : Set (Submodule F (V ⧸ π i)),
      IsDesarguesianSpread E 2 S' ∧ Set.range (projSystemProj π i) ⊆ S') :
    ∃ S : Set (Submodule F V), IsDesarguesianSpread E 3 S ∧ Set.range π ⊆ S :=
  PaperLib.Projectivization.subsetDesarguesianSpread_iff.mp <|
    PaperLib.Projectivization.rottey_van_de_voorde_thas_pseudoOval_spread heven hq hprime hπ
      fun i ↦ PaperLib.Projectivization.subsetDesarguesianSpread_iff.mpr (hproj i)

/-- **Result 4.4** (`main.tex:546-549`, Ball–Gamboa–Lavrauw, proved strictly under standard Lean
axioms): a pseudo-arc `π` of lines in `PG(2k - 1, q)` (`h = 2`, `k ≥ 2`) of size strictly greater
than `q + k`, having a `(k + 1)`-subset `S₀` whose projections from all `(k - 2)`-subsets lie in
Desarguesian spreads, is contained in a Desarguesian spread.

Note: `main.tex:546-549` informally states `|ι| ≥ q + k`; in even characteristic this boundary is
false at `q = 4`, `k = 3`, `|ι| = 7` (see `exists_counterexample_result_4_4_card_four`), whereas
the strict bound `q + k < |ι|` holds for all finite fields and `q + k ≤ |ι|` holds for all odd `q`
(see `result_4_4_of_odd`). -/
theorem result_4_4
    {F E V ι : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Fintype ι]
    {k : ℕ} (hh : Module.finrank F E = 2) (hk : 2 ≤ k)
    {π : ι → Submodule F V}
    (hπ : IsPseudoArc 2 k π)
    (hsize : Nat.card F + k < Fintype.card ι)
    (S₀ : Finset ι) (hS₀ : S₀.card = k + 1)
    (hproj : ∀ A : Finset ι, A ⊆ S₀ → A.card = k - 2 →
      ∃ S' : Set (Submodule F (V ⧸ (⨆ i ∈ (A : Set ι), π i))),
        IsDesarguesianSpread E 2 S' ∧ Set.range (projSystemProjSet π (A : Set ι)) ⊆ S') :
    ∃ S : Set (Submodule F V), IsDesarguesianSpread E k S ∧ Set.range π ⊆ S :=
  PaperLib.Projectivization.subsetDesarguesianSpread_iff.mp <|
    PaperLib.Projectivization.ball_gamboa_lavrauw_pseudoArc_line_spread hh hk hπ hsize S₀ hS₀
      fun A hAS₀ hAc ↦
        PaperLib.Projectivization.subsetDesarguesianSpread_iff.mpr (hproj A hAS₀ hAc)

/-- **Result 4.4 (odd-order case)** (`main.tex:546-549`, proved strictly under standard Lean
axioms): when `Nat.card F` is odd, the non-strict bound `Nat.card F + k ≤ Fintype.card ι`
suffices. -/
theorem result_4_4_of_odd
    {F E V ι : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Fintype ι]
    (hodd : Odd (Nat.card F))
    {k : ℕ} (hh : Module.finrank F E = 2) (hk : 2 ≤ k)
    {π : ι → Submodule F V}
    (hπ : IsPseudoArc 2 k π)
    (hsize : Nat.card F + k ≤ Fintype.card ι)
    (S₀ : Finset ι) (hS₀ : S₀.card = k + 1)
    (hproj : ∀ A : Finset ι, A ⊆ S₀ → A.card = k - 2 →
      ∃ S' : Set (Submodule F (V ⧸ (⨆ i ∈ (A : Set ι), π i))),
        IsDesarguesianSpread E 2 S' ∧ Set.range (projSystemProjSet π (A : Set ι)) ⊆ S') :
    ∃ S : Set (Submodule F V), IsDesarguesianSpread E k S ∧ Set.range π ⊆ S :=
  PaperLib.Projectivization.subsetDesarguesianSpread_iff.mp <|
    PaperLib.Projectivization.ball_gamboa_lavrauw_pseudoArc_line_spread_of_odd
      hodd hh hk hπ hsize S₀ hS₀ fun A hAS₀ hAc ↦
        PaperLib.Projectivization.subsetDesarguesianSpread_iff.mpr (hproj A hAS₀ hAc)

/-- **Disproof of the non-strict boundary of Result 4.4 in even characteristic**
(`main.tex:546-549`, proved strictly under standard Lean axioms):
over `GF(4)` with quadratic extension `GF(16)` and `k = 3`, there exists a `7`-element pseudo-arc
of lines (`|ι| = 7 = |F| + 3`) with a `4`-element subset `S₀` whose `1`-element projections all
lie in Desarguesian spreads modeled on `Fin 2 → GF(16)`, yet `π` is not contained in any
Desarguesian spread modeled on `Fin 3 → GF(16)`. -/
theorem exists_counterexample_result_4_4_card_four :
    ∃ (F E : Type) (_ : Field F) (_ : Finite F) (_ : Field E) (_ : Finite E) (_ : Algebra F E)
      (π : Fin 7 → Submodule F (Fin 3 → Fin 2 → F)) (S₀ : Finset (Fin 7)),
      Nat.card F = 4 ∧
      Module.finrank F E = 2 ∧
      IsPseudoArc 2 3 π ∧
      Fintype.card (Fin 7) = Nat.card F + 3 ∧
      S₀.card = 3 + 1 ∧
      (∀ A : Finset (Fin 7), A ⊆ S₀ → A.card = 3 - 2 →
        ∃ S' : Set (Submodule F ((Fin 3 → Fin 2 → F) ⧸ (⨆ i ∈ (A : Set (Fin 7)), π i))),
          IsDesarguesianSpread E 2 S' ∧ Set.range (projSystemProjSet π (A : Set (Fin 7))) ⊆ S') ∧
      ¬ ∃ S : Set (Submodule F (Fin 3 → Fin 2 → F)),
        IsDesarguesianSpread E 3 S ∧ Set.range π ⊆ S := by
  obtain ⟨F, E, hFf, hFfin, hEf, hEfin, hAlg, π, S₀, hq, hE, hπ, hcard, hS₀, hproj, hnot⟩ :=
    PaperLib.Projectivization.exists_counterexample_ball_gamboa_lavrauw_card_four
  exact ⟨F, E, hFf, hFfin, hEf, hEfin, hAlg, π, S₀, hq, hE, hπ, hcard, hS₀,
    fun A hAS₀ hAc ↦ PaperLib.Projectivization.subsetDesarguesianSpread_iff.mp (hproj A hAS₀ hAc),
    fun hS ↦ hnot (PaperLib.Projectivization.subsetDesarguesianSpread_iff.mpr hS)⟩

/-- **Result 4.5, Part 1** (`main.tex:553-561`): coding-theoretic translation of Result 4.2
(Penttila–Van de Voorde) via Lemma 3.10 (`associatedProjSystem_codeProj_pglEquivalent`).

Note: `main.tex:557` informally states "at least"; as in `result_4_2`, the underlying theorem
(Penttila–Van de Voorde, *Finite Fields Appl.* 22 (2013), Theorem 3.1) requires the strict bound
`A.ncard < Fintype.card ι` so that every `|ι|`-arc in `PG(2, q^h)` lies in a conic. -/
theorem result_4_5_part1
    {F E ι : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    [Fintype ι] [DecidableEq E] {C : Submodule F (ι → E)}
    (hC : IsAdditiveMDS C 3) (hodd : Odd (Fintype.card F))
    (hn : ∀ A : Set (Projectivization E (Fin 3 → E)), Projectivization.IsPlanarArc A →
      (∀ Q : QuadraticForm E (Fin 3 → E), Q.Nondegenerate →
        ¬ A ⊆ Projectivization.projectiveQuadric Q) → A.ncard < Fintype.card ι)
    (hproj : ∃ i : ι, IsEquivalentToLinear (codeProj C i)) :
    IsEquivalentToLinear C := by
  classical
  have hne : C ≠ ⊥ := hC.ne_bot (by omega)
  have hle := singleton_bound_fLinearCode hne
  rw [(isAdditiveMDS_iff.mp hC).1] at hle
  have h3 : 3 ≤ Fintype.card ι - (C : Set (ι → E)).hammingMinDist + 1 :=
    Nat.le_of_mul_le_mul_right hle Module.finrank_pos
  have hd_pos : 0 < (C : Set (ι → E)).hammingMinDist := by
    rw [Set.hammingMinDist_pos_iff]
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨x, hx, 0, C.zero_mem, hx0⟩
  have hcard : 3 ≤ Fintype.card ι := by omega
  let bE : Module.Basis (Fin (Module.finrank F E)) F E := Module.finBasis F E
  let bC : Module.Basis (Fin (3 * Module.finrank F E)) F C :=
    Module.finBasisOfFinrankEq F C (isAdditiveMDS_iff.mp hC).1
  obtain ⟨i, hi_lin⟩ := hproj
  have hodd' : Odd (Nat.card F) := by rwa [Nat.card_eq_fintype_card]
  exact (isEquivalentToLinear_iff_subset_desarguesianSpread bC bE
    (fun j ↦ hC.exists_apply_ne_zero (by omega) hcard j)).mpr <|
    result_4_2 hodd' ((isAdditiveMDS_iff_isPseudoArc bC bE (by omega) hcard).mp hC) hn
      ⟨i, exists_spread_projSystemProj_of_linear hC hcard bE bC hi_lin⟩

/-- **Result 4.5, Part 2** (`main.tex:553-561`): coding-theoretic translation of Result 4.3
(Rottey–Van de Voorde and Thas) via Lemma 3.10 (`associatedProjSystem_codeProj_pglEquivalent`). -/
theorem result_4_5_part2
    {F E ι : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    [Fintype ι] [DecidableEq E] {C : Submodule F (ι → E)}
    (hC : IsAdditiveMDS C 3) (heven : Even (Fintype.card F)) (hq : 2 < Fintype.card F)
    (hprime : Nat.Prime (Module.finrank F E))
    (hcard : Fintype.card ι = Fintype.card F ^ Module.finrank F E + 1)
    (hproj : ∀ i : ι, IsEquivalentToLinear (codeProj C i)) :
    IsEquivalentToLinear C := by
  classical
  have hcard3 : 3 ≤ Fintype.card ι := by
    have hpow : 2 ≤ Fintype.card F ^ Module.finrank F E :=
      (by omega : 2 ≤ Fintype.card F).trans <| (pow_one _).symm.le.trans <|
        Nat.pow_le_pow_right (by omega) hprime.one_le
    omega
  let bE : Module.Basis (Fin (Module.finrank F E)) F E := Module.finBasis F E
  let bC : Module.Basis (Fin (3 * Module.finrank F E)) F C :=
    Module.finBasisOfFinrankEq F C (isAdditiveMDS_iff.mp hC).1
  have heven' : Even (Nat.card F) := by rwa [Nat.card_eq_fintype_card]
  have hq' : 2 < Nat.card F := by rwa [Nat.card_eq_fintype_card]
  exact (isEquivalentToLinear_iff_subset_desarguesianSpread bC bE
    (fun j ↦ hC.exists_apply_ne_zero (by omega) hcard3 j)).mpr <|
    result_4_3 heven' hq' hprime
      (isPseudoOval_fintype_iff.mpr
        ⟨(isAdditiveMDS_iff_isPseudoArc bC bE (by omega) hcard3).mp hC, hcard⟩)
      (fun i ↦ exists_spread_projSystemProj_of_linear hC hcard3 bE bC (hproj i))

/-- **Result 4.6** (`ResGamboaCodes`, `main.tex:563-568`, proved strictly under standard Lean
axioms): coding-theoretic translation of Result 4.4 (`result_4_4`) via the subset version of
Lemma 3.10 (`associatedProjSystem_codeProjSet_pglEquivalent`), with the sharp strict length bound
`Fintype.card F + k < Fintype.card ι` (for odd `Fintype.card F`, `Fintype.card F + k ≤
Fintype.card ι` suffices; see `result_4_6_of_odd`). -/
theorem result_4_6
    {F E ι : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    [Fintype ι] [DecidableEq E] {k : ℕ} {C : Submodule F (ι → E)}
    (hh : Module.finrank F E = 2) (hk : 2 ≤ k) (hC : IsAdditiveMDS C k)
    (hcard : Fintype.card F + k < Fintype.card ι)
    (S₀ : Finset ι) (hS₀ : S₀.card = k + 1)
    (hproj : ∀ A : Finset ι, A ⊆ S₀ → A.card = k - 2 →
      IsEquivalentToLinear (codeProjSet C (A : Set ι))) :
    IsEquivalentToLinear C := by
  classical
  have hkn : k ≤ Fintype.card ι := by omega
  let bE : Module.Basis (Fin 2) F E := Module.finBasisOfFinrankEq F E hh
  have hCdim : Module.finrank F C = k * 2 := by rw [(isAdditiveMDS_iff.mp hC).1, hh]
  let bC : Module.Basis (Fin (k * 2)) F C := Module.finBasisOfFinrankEq F C hCdim
  have hsize' : Nat.card F + k < Fintype.card ι := by
    rwa [Nat.card_eq_fintype_card]
  refine (isEquivalentToLinear_iff_subset_desarguesianSpread bC bE
    (fun j ↦ hC.exists_apply_ne_zero (by omega) hkn j)).mpr <|
    result_4_4 hh hk ((isAdditiveMDS_iff_isPseudoArc bC bE hk hkn).mp hC) hsize' S₀ hS₀
      fun A hAS₀ hAc ↦
        exists_spread_projSystemProjSet_of_linear hh hk hC hkn bE bC A hAc (hproj A hAS₀ hAc)

/-- **Result 4.6 (odd-order case)** (`ResGamboaCodes`, `main.tex:563-568`, proved strictly under
standard Lean axioms): coding-theoretic translation of `result_4_4_of_odd` for finite fields `F`
of odd order, where the non-strict bound `Fintype.card F + k ≤ Fintype.card ι` suffices. -/
theorem result_4_6_of_odd
    {F E ι : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    [Fintype ι] [DecidableEq E] {k : ℕ} {C : Submodule F (ι → E)}
    (hodd : Odd (Fintype.card F))
    (hh : Module.finrank F E = 2) (hk : 2 ≤ k) (hC : IsAdditiveMDS C k)
    (hcard : Fintype.card F + k ≤ Fintype.card ι)
    (S₀ : Finset ι) (hS₀ : S₀.card = k + 1)
    (hproj : ∀ A : Finset ι, A ⊆ S₀ → A.card = k - 2 →
      IsEquivalentToLinear (codeProjSet C (A : Set ι))) :
    IsEquivalentToLinear C := by
  classical
  have hkn : k ≤ Fintype.card ι := by omega
  let bE : Module.Basis (Fin 2) F E := Module.finBasisOfFinrankEq F E hh
  have hCdim : Module.finrank F C = k * 2 := by rw [(isAdditiveMDS_iff.mp hC).1, hh]
  let bC : Module.Basis (Fin (k * 2)) F C := Module.finBasisOfFinrankEq F C hCdim
  have hodd' : Odd (Nat.card F) := by rwa [Nat.card_eq_fintype_card]
  have hsize' : Nat.card F + k ≤ Fintype.card ι := by
    rwa [Nat.card_eq_fintype_card]
  refine (isEquivalentToLinear_iff_subset_desarguesianSpread bC bE
    (fun j ↦ hC.exists_apply_ne_zero (by omega) hkn j)).mpr <|
    result_4_4_of_odd hodd' hh hk ((isAdditiveMDS_iff_isPseudoArc bC bE hk hkn).mp hC) hsize' S₀
      hS₀ fun A hAS₀ hAc ↦
        exists_spread_projSystemProjSet_of_linear hh hk hC hkn bE bC A hAc (hproj A hAS₀ hAc)

end Section4ExternalResults

end Papers.arxiv_2209_09767
