module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Stekolshchik, "Extending Snow's
   algorithm for computations in the finite Weyl groups", arXiv:2212.03156 (v1),
   https://arxiv.org/abs/2212.03156, DOI: https://doi.org/10.1186/s13663-023-00755-w. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
public import Papers.arxiv_2212_03156.ExtendedSnow
public import Papers.arxiv_2212_03156.TypeD4RootSystem

import all Papers.arxiv_2212_03156.SnowAlgorithm
import all Papers.arxiv_2212_03156.TypeD4RootSystem
import Papers.arxiv_2212_03156.D4ConjugacyClasses

/-!
# Level Partition, Single-Pass Inverse Pairing, and Explicit Tables of $W(D_4)$

This module formalizes the complete execution of Extended Snow's algorithm on the finite Weyl group
$W(D_4)$, its single-pass dictionary inverse pairing across all $13$ Coxeter-length levels, the
concrete sample level tables and Python output verification, the matrix discrepancy in the printed
level-$2$ table for $s_2 s_4$, and the maximal-level sharpness witness for singular dominant
weights studied by Rafael Stekolshchik (`arXiv:2212.03156v1`), proved under standard Lean axioms.

## Main declarations

- **Integral Extended Snow on $D_4$ and canonical root-system bridge**:
  `Papers.arxiv_2212_03156.d4SnowDoubleLevels`, `Papers.arxiv_2212_03156.d4DynkinValid`,
  `Papers.arxiv_2212_03156.d4RationalRootSystem`, `Papers.arxiv_2212_03156.d4RationalBase`,
  `Papers.arxiv_2212_03156.d4RationalSupportEquiv`, `Papers.arxiv_2212_03156.d4SnowElemToRat`,
  `Papers.arxiv_2212_03156.map_d4SnowElemToRat_d4SnowDoubleLevels`,
  `Papers.arxiv_2212_03156.mem_d4SnowDoubleLevels_invariant`,
  `Papers.arxiv_2212_03156.nodup_matr_d4SnowDoubleLevels`,
  `Papers.arxiv_2212_03156.nodup_wordProd_d4SnowDoubleLevels`.
- **Exact level partition, palindromic symmetry, and complete $W(D_4)$ enumeration**:
  `Papers.arxiv_2212_03156.d4SnowDoubleLevels_eq_nil_of_ge_thirteen`,
  `Papers.arxiv_2212_03156.d4SnowDoubleLevels_thirteen`,
  `Papers.arxiv_2212_03156.d4SnowLevelSizes`,
  `Papers.arxiv_2212_03156.map_length_d4SnowDoubleLevels`,
  `Papers.arxiv_2212_03156.sum_length_d4SnowDoubleLevels`,
  `Papers.arxiv_2212_03156.length_d4SnowDoubleLevels_palindromic`,
  `Papers.arxiv_2212_03156.d4AllSnowWords`,
  `Papers.arxiv_2212_03156.length_d4AllSnowWords`,
  `Papers.arxiv_2212_03156.nodup_d4AllSnowWords`,
  `Papers.arxiv_2212_03156.mem_d4AllSnowWords`.
- **Single-pass inverse pairing on $D_4$ and strict dictionary bound**:
  `Papers.arxiv_2212_03156.dict_snowSinglePassPairing_d4SnowDoubleLevels`,
  `Papers.arxiv_2212_03156.map_involutions_length_d4SnowDoubleLevels`,
  `Papers.arxiv_2212_03156.sum_involutions_length_d4SnowDoubleLevels`,
  `Papers.arxiv_2212_03156.natCard_d4WeylGroup_sq_eq_one`,
  `Papers.arxiv_2212_03156.map_pairs_length_d4SnowDoubleLevels`,
  `Papers.arxiv_2212_03156.sum_pairs_length_d4SnowDoubleLevels`,
  `Papers.arxiv_2212_03156.two_mul_pairs_lt_length_d4SnowDoubleLevels`.
- **Explicit level tables ($0, 1, 2, 11, 12$) and printed $s_2 s_4$ matrix witness**:
  `Papers.arxiv_2212_03156.d4SnowDoubleLevels_zero`,
  `Papers.arxiv_2212_03156.d4SnowDoubleLevels_one_words`,
  `Papers.arxiv_2212_03156.d4SnowDoubleLevels_one_weights`,
  `Papers.arxiv_2212_03156.d4SnowDoubleLevels_one_matrices`,
  `Papers.arxiv_2212_03156.d4Level2ExpectedWords`,
  `Papers.arxiv_2212_03156.d4Level2ExpectedWeights`,
  `Papers.arxiv_2212_03156.d4Level2ExpectedMatrix`,
  `Papers.arxiv_2212_03156.d4SnowDoubleLevels_two_words`,
  `Papers.arxiv_2212_03156.d4SnowDoubleLevels_two_weights`,
  `Papers.arxiv_2212_03156.d4SnowDoubleLevels_two_matrices`,
  `Papers.arxiv_2212_03156.d4SnowDoubleLevels_two_pairing`,
  `Papers.arxiv_2212_03156.d4PrintedTable53S2S4Matrix`,
  `Papers.arxiv_2212_03156.d4WordMatrix_s2_s4_ne_printed`,
  `Papers.arxiv_2212_03156.d4WordMatrix_s2_s4_pow_three`,
  `Papers.arxiv_2212_03156.d4PrintedTable53S2S4Matrix_pow_three_ne_one`,
  `Papers.arxiv_2212_03156.d4PrintedTable53S2S4Matrix_mul_s4_s2_ne_one`,
  `Papers.arxiv_2212_03156.d4SnowDoubleLevels_eleven_words`,
  `Papers.arxiv_2212_03156.d4SnowDoubleLevels_eleven_weights`,
  `Papers.arxiv_2212_03156.d4SnowDoubleLevels_eleven_pairing`,
  `Papers.arxiv_2212_03156.d4SnowDoubleLevels_twelve`,
  `Papers.arxiv_2212_03156.d4Level12Word_eq_d4Class12Word`.
- **Singular dominant weight maximal-level sharpness on $D_4$**:
  `Papers.arxiv_2212_03156.d4FirstFundWeightRat`,
  `Papers.arxiv_2212_03156.d4FirstFundWeightRat_mem_dominantWeightSet`,
  `Papers.arxiv_2212_03156.d4FirstFundWeightRat_ne_zero`,
  `Papers.arxiv_2212_03156.map_ncard_orbitLevel_d4FirstFundWeightRat`,
  `Papers.arxiv_2212_03156.orbitLevel_d4FirstFundWeightRat_six_nonempty`,
  `Papers.arxiv_2212_03156.orbitLevel_d4FirstFundWeightRat_eq_empty_of_ge_seven`,
  `Papers.arxiv_2212_03156.orbitLevel_d4FirstFundWeightRat_ncard_posRoots_eq_empty`,
  `Papers.arxiv_2212_03156.ncard_orbit_d4FirstFundWeightRat`.

## Source correspondence

- §1.2 (`Intro.tex`, lines 88–95) and Appendix B.1–B.4 (`App_implem.tex`, ,
  , lines 44 and 259–309): `d4SnowDoubleLevels`,
  `d4SnowDoubleLevels_eq_nil_of_ge_thirteen`, `map_length_d4SnowDoubleLevels`,
  `sum_length_d4SnowDoubleLevels`, `d4AllSnowWords`, `nodup_d4AllSnowWords`, `mem_d4AllSnowWords`.
- §2.3 (`Intro.tex`, lines 189–210): `d4FirstFundWeightRat_mem_dominantWeightSet`,
  `map_ncard_orbitLevel_d4FirstFundWeightRat`,
  `orbitLevel_d4FirstFundWeightRat_six_nonempty`,
  `orbitLevel_d4FirstFundWeightRat_eq_empty_of_ge_seven`,
  `orbitLevel_d4FirstFundWeightRat_ncard_posRoots_eq_empty`,
  `ncard_orbit_d4FirstFundWeightRat`.
- §3.3 Remark 3.1 (`Intro.tex`, lines 448–460) and §4.1 Table 4.2:
  `dict_snowSinglePassPairing_d4SnowDoubleLevels`, `map_involutions_length_d4SnowDoubleLevels`,
  `sum_involutions_length_d4SnowDoubleLevels`, `natCard_d4WeylGroup_sq_eq_one`,
  `map_pairs_length_d4SnowDoubleLevels`, `two_mul_pairs_lt_length_d4SnowDoubleLevels`.
- §5 (, Tables  through ):
  `d4SnowDoubleLevels_zero`, `d4SnowDoubleLevels_one_words`, `d4SnowDoubleLevels_two_words`,
  `d4SnowDoubleLevels_two_matrices`, `d4SnowDoubleLevels_two_pairing`,
  `d4SnowDoubleLevels_eleven_words`, `d4SnowDoubleLevels_eleven_weights`,
  `d4SnowDoubleLevels_eleven_pairing`, `d4SnowDoubleLevels_twelve`,
  `d4Level12Word_eq_d4Class12Word`.

## Formalization Notes

- §5, Table 5.3 (, `D4_LevelLatex_0_1_2.tex`, lines 148–151): for level-$2$
  element $8$ ($s_2 s_4$, paired with inverse element $5$), rows $2$–$4$ of the $4 \times 4$
  representation matrix are printed as $[1, 0, -1, 1]$, $[0, 0, -1, 0]$, $[0, 1, 0, 1]$, which
  fails $(s_2 s_4)^3 = I_4$ and fails to invert element $5$ ($s_4 s_2$), whereas the matrix of
  $s_2 s_4$ has rows $[1, 0, 1, -1]$, $[0, 0, 1, 0]$, $[0, 1, 0, -1]$ as produced by the Python
  output in Appendix B.4 (`App_implem.tex`, lines 304–307); see `d4WordMatrix_s2_s4_ne_printed`,
  `d4WordMatrix_s2_s4_pow_three`, `d4PrintedTable53S2S4Matrix_pow_three_ne_one`, and
  `d4PrintedTable53S2S4Matrix_mul_s4_s2_ne_one`.
- §2.3 (`Intro.tex`, lines 200–202): when $\mu \in \Lambda^+$ is a nonzero singular dominant weight
  rather than a regular dominant weight in the open chamber $C$, the maximal nonempty level $N$ of
  $W \cdot \mu$ can be strictly smaller than $|\Phi^+|$; for the first fundamental weight
  $\bar\omega_1$ of $D_4$, the orbit $W(D_4) \cdot \bar\omega_1$ has size $8 < 192$ and maximal
  nonempty level $6 < 12 = |\Phi^+|$, so levels $7$ through $12$ are empty
  (`orbitLevel_d4FirstFundWeightRat_six_nonempty`,
  `orbitLevel_d4FirstFundWeightRat_eq_empty_of_ge_seven`,
  `orbitLevel_d4FirstFundWeightRat_ncard_posRoots_eq_empty`).
-/

public section

namespace Papers.arxiv_2212_03156

open Function Set

/-! ### Section 1: Integral Extended Snow on $D_4$ and Rational Root-System Bridge -/

/-- Executable level-by-level Extended Snow enumerator for $W(D_4)$ over `ℤ`, using the Bourbaki
Cartan matrix `d4CartanMatrix`, the $4 \times 4$ integral reflection matrices `d4ReflMatrix`,
standard generator order `[0, 1, 2, 3]`, and regular dominant starting weight `(1, 1, 1, 1)`. -/
def d4SnowDoubleLevels (k : ℕ) :
    List (SnowDoubleElem (Fin 4) ℤ (Matrix (Fin 4) (Fin 4) ℤ)) :=
  snowDoubleLevels d4CartanMatrix d4ReflMatrix (List.finRange 4) (fun _ ↦ 1) k

/-- Definitional unfolding of `d4SnowDoubleLevels`. -/
lemma d4SnowDoubleLevels_def (k : ℕ) :
    d4SnowDoubleLevels k =
      snowDoubleLevels d4CartanMatrix d4ReflMatrix (List.finRange 4) (fun _ ↦ 1) k := (rfl)

/-- Validity of `TauCeti.DynkinType.D 4` (`4 ≤ 4`). -/
theorem d4DynkinValid : (TauCeti.DynkinType.D 4).Valid :=
  TauCeti.DynkinType.valid_D.mpr (by decide)

/-- The canonical rational root system of type $D_4$ (`24` roots on `Fin 4 → ℚ`). -/
noncomputable abbrev d4RationalRootSystem :=
  (TauCeti.DynkinType.D 4).rationalRootSystem d4DynkinValid

/-- The Bourbaki-numbered pinned base of `d4RationalRootSystem`. -/
noncomputable abbrev d4RationalBase :=
  (TauCeti.DynkinType.D 4).rationalBase d4DynkinValid

/-- Bourbaki simple-root equivalence `Fin 4 ≃ d4RationalBase.support`. -/
noncomputable def d4RationalSupportEquiv : Fin 4 ≃ d4RationalBase.support :=
  (finCongr (TauCeti.DynkinType.rank_D 4).symm).trans
    ((TauCeti.DynkinType.D 4).simpleSupportEquiv d4DynkinValid)

private instance instFlipIsReducedD4Rational : d4RationalRootSystem.flip.IsReduced :=
  d4RationalRootSystem.flip_isReduced

/-- Finiteness instance for the Weyl group of `d4RationalRootSystem`. -/
scoped instance instFiniteD4RationalWeylGroup : Finite d4RationalRootSystem.weylGroup :=
  RootPairing.finite_weylGroup d4RationalRootSystem

private lemma d4RationalSupportEquiv_eq (i : Fin 4) :
    d4RationalSupportEquiv i =
      (TauCeti.DynkinType.D 4).simpleSupportEquiv d4DynkinValid ⟨i.1, i.2⟩ := rfl

/-- On `d4RationalRootSystem`, the number of positive roots is `12`. -/
theorem ncard_posRoots_d4Rational :
    (TauCeti.posRoots d4RationalRootSystem d4RationalBase).ncard = 12 := by
  rw [TauCeti.ncard_posRoots_eq_natCard_div_two]
  have hnum : (TauCeti.DynkinType.D 4).numRoots = 24 := by decide
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, hnum]

/-- `baseCartan` on `d4RationalRootSystem` coincides with `d4CartanMatrix`. -/
@[simp]
theorem baseCartan_d4Rational :
    baseCartan d4RationalRootSystem d4RationalBase d4RationalSupportEquiv = d4CartanMatrix := by
  ext i j
  rw [baseCartan_apply, d4RationalSupportEquiv_eq, d4RationalSupportEquiv_eq,
    (TauCeti.DynkinType.D 4).cartanMatrix_rationalBase d4DynkinValid ⟨i.1, i.2⟩ ⟨j.1, j.2⟩,
    TauCeti.DynkinType.cartanMatrix_D, d4CartanMatrix_def]
  rfl

/-- `reindexedCartan` on `d4RationalRootSystem` coincides with `d4CartanMatrix`. -/
@[simp]
theorem reindexedCartan_d4Rational :
    reindexedCartan d4RationalRootSystem d4RationalBase d4RationalSupportEquiv =
      d4CartanMatrix := by
  ext i j
  change d4RationalBase.cartanMatrix (d4RationalSupportEquiv i) (d4RationalSupportEquiv j) =
    d4CartanMatrix i j
  rw [← baseCartan_apply, baseCartan_d4Rational]

/-- Evaluation of `baseCoords` on `d4RationalRootSystem` along `d4RationalSupportEquiv`. -/
@[simp]
theorem baseCoords_d4Rational_apply (v : Fin (TauCeti.DynkinType.D 4).rank → ℚ) (i : Fin 4) :
    baseCoords d4RationalRootSystem d4RationalBase d4RationalSupportEquiv v i = v ⟨i.1, i.2⟩ := by
  rw [baseCoords_apply, weightCoords_apply, d4RationalSupportEquiv_eq]
  exact coroot'_rationalRootSystem_simpleSupportEquiv (.D 4) d4DynkinValid ⟨i.1, i.2⟩ v

/-- Evaluation of `reindexedCoords` on `d4RationalRootSystem` along `d4RationalSupportEquiv`. -/
@[simp]
theorem reindexedCoords_d4Rational_apply (v : Fin (TauCeti.DynkinType.D 4).rank → ℚ) (i : Fin 4) :
    reindexedCoords d4RationalRootSystem d4RationalBase d4RationalSupportEquiv v i =
      v ⟨i.1, i.2⟩ := by
  change weightCoords d4RationalRootSystem d4RationalBase v (d4RationalSupportEquiv i) =
    v ⟨i.1, i.2⟩
  rw [← baseCoords_apply, baseCoords_d4Rational_apply]

/-- On `d4RationalRootSystem`, `baseCoords` maps the all-ones vector to `fun _ : Fin 4 ↦ 1`. -/
theorem baseCoords_d4Rational_ones :
    baseCoords d4RationalRootSystem d4RationalBase d4RationalSupportEquiv (fun _ ↦ (1 : ℚ)) =
      fun _ ↦ (1 : ℚ) := by
  ext i; rw [baseCoords_d4Rational_apply]

/-- Over `ℚ`, `simpleReflMatrix d4CartanMatrix p` coincides entrywise with the rational cast of
`d4ReflMatrix p`. -/
theorem simpleReflMatrix_d4CartanMatrix_rat (p : Fin 4) :
    simpleReflMatrix (R := ℚ) d4CartanMatrix p = (d4ReflMatrix p).map (Int.cast : ℤ → ℚ) := by
  ext q r
  rw [simpleReflMatrix_apply, Matrix.map_apply]
  have hint : ((if q = r then (1 : ℤ) else 0) - if q = p then d4CartanMatrix r p else 0) =
      d4ReflMatrix p q r := by
    fin_cases p <;> fin_cases q <;> fin_cases r <;> decide
  rw [← hint]
  push_cast
  split_ifs <;> simp

/-- Casts an integral `SnowDoubleElem` over `ℤ` to `ℚ` on weight coordinates and matrix entries. -/
def d4SnowElemToRat (d : SnowDoubleElem (Fin 4) ℤ (Matrix (Fin 4) (Fin 4) ℤ)) :
    SnowDoubleElem (Fin 4) ℚ (Matrix (Fin 4) (Fin 4) ℚ) where
  weight i := (d.weight i : ℚ)
  word := d.word
  wordInv := d.wordInv
  matr := d.matr.map (Int.cast : ℤ → ℚ)
  matrInv := d.matrInv.map (Int.cast : ℤ → ℚ)

/-- Definitional unfolding of `d4SnowElemToRat`. -/
lemma d4SnowElemToRat_def (d : SnowDoubleElem (Fin 4) ℤ (Matrix (Fin 4) (Fin 4) ℤ)) :
    d4SnowElemToRat d =
      { weight := fun i ↦ (d.weight i : ℚ)
        word := d.word
        wordInv := d.wordInv
        matr := d.matr.map (Int.cast : ℤ → ℚ)
        matrInv := d.matrInv.map (Int.cast : ℤ → ℚ) } := (rfl)

/-- Injectivity of `d4SnowElemToRat`. -/
theorem d4SnowElemToRat_injective : Injective d4SnowElemToRat := by
  intro d₁ d₂ h
  rw [d4SnowElemToRat_def, d4SnowElemToRat_def, SnowDoubleElem.ext_iff] at h
  obtain ⟨hwt, hw, hwInv, hmat, hmatInv⟩ := h
  refine SnowDoubleElem.ext ?_ hw hwInv ?_ ?_
  · ext i; exact Int.cast_injective (congrFun hwt i)
  · ext r c; exact Int.cast_injective (congrFun (congrFun hmat r) c)
  · ext r c; exact Int.cast_injective (congrFun (congrFun hmatInv r) c)

private lemma matrix_map_intCast_mul (A B : Matrix (Fin 4) (Fin 4) ℤ) :
    (A * B).map (Int.cast : ℤ → ℚ) =
      A.map (Int.cast : ℤ → ℚ) * B.map (Int.cast : ℤ → ℚ) := by
  ext r c
  simp [Matrix.mul_apply]

private lemma snowCoordReflect_intCast (C : Matrix (Fin 4) (Fin 4) ℤ) (p : Fin 4)
    (y : Fin 4 → ℤ) :
    snowCoordReflect C p (fun i ↦ (y i : ℚ)) =
      fun i ↦ ((snowCoordReflect C p y i : ℤ) : ℚ) := by
  ext q
  simp [snowCoordReflect_apply]

private lemma snowAcceptsCoord_intCast (C : Matrix (Fin 4) (Fin 4) ℤ) (y : Fin 4 → ℤ)
    (p : Fin 4) :
    snowAcceptsCoord C (List.finRange 4) (fun i ↦ (y i : ℚ)) p =
      snowAcceptsCoord C (List.finRange 4) y p := by
  apply Bool.eq_iff_iff.mpr
  rw [snowAcceptsCoord_eq_true_iff C List.mem_finRange,
    snowAcceptsCoord_eq_true_iff C List.mem_finRange, snowCoordReflect_intCast]
  exact and_congr Int.cast_pos (forall₂_congr fun q _ ↦ by dsimp only; exact_mod_cast Iff.rfl)

/-- **Bridge between integral `d4SnowDoubleLevels` and canonical `weylSnowDoubleLevels`**:
casting `d4SnowDoubleLevels k` from `ℤ` to `ℚ` via `d4SnowElemToRat` agrees identically with
`weylSnowDoubleLevels` on `d4RationalRootSystem` at regular dominant weight `fun _ ↦ 1`. -/
theorem map_d4SnowElemToRat_d4SnowDoubleLevels (k : ℕ) :
    (d4SnowDoubleLevels k).map d4SnowElemToRat =
      weylSnowDoubleLevels d4RationalRootSystem d4RationalBase d4RationalSupportEquiv
        (List.finRange 4) (fun _ ↦ (1 : ℚ)) k := by
  rw [d4SnowDoubleLevels_def]
  change (snowDoubleLevels d4CartanMatrix d4ReflMatrix (List.finRange 4) (fun _ ↦ 1) k).map
      d4SnowElemToRat =
    snowDoubleLevels (baseCartan d4RationalRootSystem d4RationalBase d4RationalSupportEquiv)
      (simpleReflMatrix (baseCartan d4RationalRootSystem d4RationalBase d4RationalSupportEquiv))
      (List.finRange 4)
      (baseCoords d4RationalRootSystem d4RationalBase d4RationalSupportEquiv (fun _ ↦ (1 : ℚ))) k
  rw [baseCartan_d4Rational, baseCoords_d4Rational_ones]
  induction k with
  | zero =>
    change [d4SnowElemToRat (snowInitialElem (fun _ ↦ 1))] = [snowInitialElem (fun _ ↦ (1 : ℚ))]
    congr 1
    rw [d4SnowElemToRat_def]
    refine SnowDoubleElem.ext rfl rfl rfl ?_ ?_ <;>
      (ext r c
       change ((1 : Matrix (Fin 4) (Fin 4) ℤ) r c : ℚ) = (1 : Matrix (Fin 4) (Fin 4) ℚ) r c
       by_cases h : r = c <;> simp [Matrix.one_apply, h])
  | succ k ih =>
    change (snowDoubleNextLevel d4CartanMatrix d4ReflMatrix (List.finRange 4)
        (snowDoubleLevels d4CartanMatrix d4ReflMatrix (List.finRange 4) (fun _ ↦ 1) k)).map
        d4SnowElemToRat =
      snowDoubleNextLevel d4CartanMatrix (simpleReflMatrix d4CartanMatrix) (List.finRange 4)
        (snowDoubleLevels d4CartanMatrix (simpleReflMatrix d4CartanMatrix) (List.finRange 4)
          (fun _ ↦ (1 : ℚ)) k)
    rw [← ih]
    change ((snowDoubleLevels d4CartanMatrix d4ReflMatrix (List.finRange 4) (fun _ ↦ 1) k).flatMap
        fun elem ↦ ((List.finRange 4).filter
          fun p ↦ snowAcceptsCoord d4CartanMatrix (List.finRange 4) elem.weight p).map
            fun p ↦ snowExtendElem d4CartanMatrix d4ReflMatrix p elem).map d4SnowElemToRat =
      (((snowDoubleLevels d4CartanMatrix d4ReflMatrix (List.finRange 4) (fun _ ↦ 1) k).map
        d4SnowElemToRat).flatMap fun elem ↦ ((List.finRange 4).filter
          fun p ↦ snowAcceptsCoord d4CartanMatrix (List.finRange 4) elem.weight p).map
            fun p ↦ snowExtendElem d4CartanMatrix (simpleReflMatrix d4CartanMatrix) p elem)
    rw [List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun elem _ ↦ ?_
    have hfilt : (List.finRange 4).filter (fun p ↦
          snowAcceptsCoord d4CartanMatrix (List.finRange 4) (d4SnowElemToRat elem).weight p) =
        (List.finRange 4).filter
          (fun p ↦ snowAcceptsCoord d4CartanMatrix (List.finRange 4) elem.weight p) := by
      refine List.filter_congr fun p _ ↦ ?_
      exact snowAcceptsCoord_intCast d4CartanMatrix elem.weight p
    rw [hfilt, List.map_map]
    refine List.map_congr_left fun p _ ↦ ?_
    refine SnowDoubleElem.ext ?_ rfl rfl ?_ ?_
    · exact (snowCoordReflect_intCast d4CartanMatrix p elem.weight).symm
    · change (d4ReflMatrix p * elem.matr).map (Int.cast : ℤ → ℚ) =
        simpleReflMatrix d4CartanMatrix p * elem.matr.map (Int.cast : ℤ → ℚ)
      rw [matrix_map_intCast_mul, simpleReflMatrix_d4CartanMatrix_rat]
    · change (elem.matrInv * d4ReflMatrix p).map (Int.cast : ℤ → ℚ) =
        elem.matrInv.map (Int.cast : ℤ → ℚ) * simpleReflMatrix d4CartanMatrix p
      rw [matrix_map_intCast_mul, simpleReflMatrix_d4CartanMatrix_rat]

/-- Algebraic and root-datum invariants satisfied by every record `elem ∈ d4SnowDoubleLevels k`. -/
theorem mem_d4SnowDoubleLevels_invariant (k : ℕ)
    {elem : SnowDoubleElem (Fin 4) ℤ (Matrix (Fin 4) (Fin 4) ℤ)}
    (helem : elem ∈ d4SnowDoubleLevels k) :
    elem.word.length = k ∧
      elem.wordInv = elem.word.reverse ∧
      elem.matr = d4WordMatrix elem.word ∧
      elem.matrInv = d4WordMatrix elem.word.reverse ∧
      elem.weight = d4WordProd elem.word • (fun _ ↦ 1) ∧
      elem.matr * elem.matrInv = 1 ∧
      elem.matrInv * elem.matr = 1 := by
  rw [d4SnowDoubleLevels_def] at helem
  have halg := mem_snowDoubleLevels_alg_invariant d4CartanMatrix d4ReflMatrix (List.finRange 4)
    (fun _ ↦ 1) d4ReflMatrix_mul_self k elem helem
  have hwt : ∀ (m : ℕ) (d : SnowDoubleElem (Fin 4) ℤ (Matrix (Fin 4) (Fin 4) ℤ)),
      d ∈ snowDoubleLevels d4CartanMatrix d4ReflMatrix (List.finRange 4) (fun _ ↦ 1) m →
      d.weight = d4WordProd d.word • (fun _ ↦ 1) := by
    intro m
    induction m with
    | zero =>
      intro d hd
      change d ∈ [snowInitialElem (fun _ ↦ 1)] at hd
      rw [List.mem_singleton] at hd
      subst hd
      change (fun _ : Fin 4 ↦ (1 : ℤ)) = d4WordProd [] • (fun _ ↦ 1)
      rw [d4WordProd_nil, one_smul]
    | succ m ih =>
      intro d hd
      change d ∈ (snowDoubleLevels d4CartanMatrix d4ReflMatrix (List.finRange 4)
        (fun _ ↦ 1) m).flatMap _ at hd
      rw [List.mem_flatMap] at hd
      obtain ⟨prev, hprev, hmem_map⟩ := hd
      rw [List.mem_map] at hmem_map
      obtain ⟨p, -, rfl⟩ := hmem_map
      change snowCoordReflect d4CartanMatrix p prev.weight =
        d4WordProd (p :: prev.word) • (fun _ ↦ 1)
      rw [d4WordProd_cons, mul_smul, ← ih prev hprev, ← vecMul_d4ReflMatrix_eq_smul,
        vecMul_d4ReflMatrix_eq_weightRefl]
      exact snowCoordReflect_def d4CartanMatrix p prev.weight
  refine ⟨halg.1, halg.2.1, ?_, ?_, hwt k elem helem, halg.2.2.2.2.1, halg.2.2.2.2.2⟩
  · rw [halg.2.2.1, ← d4WordMatrix_def]
  · rw [halg.2.2.2.1, halg.2.1, ← d4WordMatrix_def]

/-- At every level `k`, the $4 \times 4$ matrices produced by `d4SnowDoubleLevels k` are
duplicate-free. -/
theorem nodup_matr_d4SnowDoubleLevels (k : ℕ) :
    ((d4SnowDoubleLevels k).map SnowDoubleElem.matr).Nodup := by
  have hμ := ones_mem_openDominantChamber_rationalRootSystem (.D 4) d4DynkinValid
  have hrat := (nodup_matr_and_mem_weylSnowDoubleLevels_iff d4RationalRootSystem d4RationalBase
    d4RationalSupportEquiv (List.nodup_finRange 4) List.mem_finRange hμ k).1
  rw [← map_d4SnowElemToRat_d4SnowDoubleLevels k, List.map_map] at hrat
  have hcomp : ((d4SnowDoubleLevels k).map SnowDoubleElem.matr).map
      (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M.map (Int.cast : ℤ → ℚ)) =
      (d4SnowDoubleLevels k).map (SnowDoubleElem.matr ∘ d4SnowElemToRat) := by
    rw [List.map_map]
    rfl
  rw [← hcomp] at hrat
  exact List.Nodup.of_map _ hrat

/-- At every level `k`, the Weyl-group elements `d4WordProd d.word` produced by
`d4SnowDoubleLevels k` are duplicate-free. -/
theorem nodup_wordProd_d4SnowDoubleLevels (k : ℕ) :
    ((d4SnowDoubleLevels k).map (fun d ↦ d4WordProd d.word)).Nodup := by
  have hmat := nodup_matr_d4SnowDoubleLevels k
  have hmap : ((d4SnowDoubleLevels k).map (fun d ↦ d4WordProd d.word)).map
      (fun w ↦ (d4WeylToMatrixHom w : Matrix (Fin 4) (Fin 4) ℤ)) =
      (d4SnowDoubleLevels k).map SnowDoubleElem.matr := by
    rw [List.map_map]
    refine List.map_congr_left fun d hd ↦ ?_
    simp only [Function.comp_apply, coe_d4WeylToMatrixHom_wordProd]
    exact (mem_d4SnowDoubleLevels_invariant k hd).2.2.1.symm
  rw [← hmap] at hmat
  exact List.Nodup.of_map _ hmat

/-! ### Section 2: Level Partition, Palindromic Symmetry, and Complete $W(D_4)$ Enumeration -/

/-- Conceptual termination of `d4SnowDoubleLevels`: because $D_4$ has exactly $12$ positive roots,
every level `k ≥ 13` of `d4SnowDoubleLevels` is empty. -/
theorem d4SnowDoubleLevels_eq_nil_of_ge_thirteen {k : ℕ} (hk : 13 ≤ k) :
    d4SnowDoubleLevels k = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro d hd
  have hrat_mem : d4SnowElemToRat d ∈
      weylSnowDoubleLevels d4RationalRootSystem d4RationalBase d4RationalSupportEquiv
        (List.finRange 4) (fun _ ↦ (1 : ℚ)) k := by
    rw [← map_d4SnowElemToRat_d4SnowDoubleLevels k]
    exact List.mem_map_of_mem hd
  have hμ_dom : (fun _ ↦ (1 : ℚ)) ∈
      RootPairing.dominantChamber d4RationalRootSystem d4RationalBase :=
    RootPairing.openDominantChamber_subset_dominantChamber _ _
      (ones_mem_openDominantChamber_rationalRootSystem (.D 4) d4DynkinValid)
  have hinv := mem_weylSnowDoubleLevels_invariant d4RationalRootSystem d4RationalBase
    d4RationalSupportEquiv List.mem_finRange hμ_dom k hrat_mem
  have hle := weylLength_le_ncard_posRoots d4RationalRootSystem d4RationalBase
    (reindexedWordProd d4RationalRootSystem d4RationalBase d4RationalSupportEquiv
      (d4SnowElemToRat d).word)
  rw [hinv.2.2.1, ncard_posRoots_d4Rational] at hle
  omega

/-- Level `13` (`Nlevels = 13` after levels `0..12`) of `d4SnowDoubleLevels` is empty. -/
@[simp]
theorem d4SnowDoubleLevels_thirteen : d4SnowDoubleLevels 13 = [] :=
  d4SnowDoubleLevels_eq_nil_of_ge_thirteen (le_refl 13)

/-- The exact sequence of Coxeter-level sizes `[1, 4, 9, 16, 23, 28, 30, 28, 23, 16, 9, 4, 1]`
across levels `0` through `12` of $W(D_4)$. -/
def d4SnowLevelSizes : List ℕ :=
  [1, 4, 9, 16, 23, 28, 30, 28, 23, 16, 9, 4, 1]

/-- Definitional unfolding of `d4SnowLevelSizes`. -/
lemma d4SnowLevelSizes_def :
    d4SnowLevelSizes = [1, 4, 9, 16, 23, 28, 30, 28, 23, 16, 9, 4, 1] := (rfl)

private lemma length_snowDoubleLevels_eq_length_snowLevels (k : ℕ) :
    (d4SnowDoubleLevels k).length =
      (snowLevels d4CartanMatrix (List.finRange 4) (fun _ : Fin 4 ↦ (1 : ℤ)) k).length := by
  have hwt : (d4SnowDoubleLevels k).map SnowDoubleElem.weight =
      snowLevels d4CartanMatrix (List.finRange 4) (fun _ : Fin 4 ↦ (1 : ℤ)) k := by
    rw [d4SnowDoubleLevels_def]
    induction k with
    | zero => rfl
    | succ k ih =>
      change ((snowDoubleLevels d4CartanMatrix d4ReflMatrix (List.finRange 4)
          (fun _ ↦ 1) k).flatMap fun elem ↦
          ((List.finRange 4).filter
            fun p ↦ snowAcceptsCoord d4CartanMatrix (List.finRange 4) elem.weight p).map
              fun p ↦ snowExtendElem d4CartanMatrix d4ReflMatrix p elem).map
          SnowDoubleElem.weight =
        snowNextLevel d4CartanMatrix (List.finRange 4)
          (snowLevels d4CartanMatrix (List.finRange 4) (fun _ : Fin 4 ↦ (1 : ℤ)) k)
      rw [← ih, List.map_flatMap]
      change _ =
        ((snowDoubleLevels d4CartanMatrix d4ReflMatrix (List.finRange 4) (fun _ ↦ 1) k).map
          SnowDoubleElem.weight).flatMap fun y ↦
          ((List.finRange 4).filter
            fun p ↦ snowAcceptsCoord d4CartanMatrix (List.finRange 4) y p).map
              fun p ↦ snowCoordReflect d4CartanMatrix p y
      rw [List.flatMap_map]
      refine List.flatMap_congr fun elem _ ↦ ?_
      rw [List.map_map]
      rfl
  rw [← List.length_map (f := SnowDoubleElem.weight), hwt]

/-- Exact level cardinalities of `d4SnowDoubleLevels` for `k = 0, …, 12`:
`[1, 4, 9, 16, 23, 28, 30, 28, 23, 16, 9, 4, 1]`. -/
theorem map_length_d4SnowDoubleLevels :
    (List.range 13).map (fun k ↦ (d4SnowDoubleLevels k).length) = d4SnowLevelSizes := by
  have hcongr : (List.range 13).map (fun k ↦ (d4SnowDoubleLevels k).length) =
      (List.range 13).map (fun k ↦
        (snowLevels d4CartanMatrix (List.finRange 4) (fun _ : Fin 4 ↦ (1 : ℤ)) k).length) :=
    List.map_congr_left fun k _ ↦ length_snowDoubleLevels_eq_length_snowLevels k
  rw [hcongr, d4SnowLevelSizes_def]
  decide

/-- The sum of the $13$ level sizes of `d4SnowDoubleLevels` equals `192 = |W(D_4)|`. -/
theorem sum_length_d4SnowDoubleLevels :
    ((List.range 13).map (fun k ↦ (d4SnowDoubleLevels k).length)).sum = 192 := by
  rw [map_length_d4SnowDoubleLevels, d4SnowLevelSizes_def]
  decide

/-- Palindromic Poincaré symmetry of the $D_4$ level sizes: `|L_k| = |L_{12 - k}|` for every
`k ≤ 12`. -/
theorem length_d4SnowDoubleLevels_palindromic {k : ℕ} (hk : k ≤ 12) :
    (d4SnowDoubleLevels k).length = (d4SnowDoubleLevels (12 - k)).length := by
  have hget : ∀ m : ℕ, m < 13 →
      some (d4SnowDoubleLevels m).length = d4SnowLevelSizes[m]? := by
    intro m hm
    have h := congrArg (fun L : List ℕ ↦ L[m]?) map_length_d4SnowDoubleLevels
    simpa [hm] using h
  apply Option.some.inj
  rw [hget k (by omega), hget (12 - k) (by omega), d4SnowLevelSizes_def]
  interval_cases k <;> decide

/-- Concatenation across levels `0..12` of all Weyl-group elements `d4WordProd d.word` generated
by `d4SnowDoubleLevels`. -/
noncomputable def d4AllSnowWords : List d4RootDatum.weylGroup :=
  (List.range 13).flatMap fun k ↦ (d4SnowDoubleLevels k).map fun d ↦ d4WordProd d.word

/-- Definitional unfolding of `d4AllSnowWords`. -/
lemma d4AllSnowWords_def :
    d4AllSnowWords =
      (List.range 13).flatMap fun k ↦ (d4SnowDoubleLevels k).map fun d ↦ d4WordProd d.word :=
  (rfl)

/-- `d4AllSnowWords` contains `192` elements. -/
theorem length_d4AllSnowWords : d4AllSnowWords.length = 192 := by
  rw [d4AllSnowWords_def, List.length_flatMap]
  simp only [List.length_map]
  exact sum_length_d4SnowDoubleLevels

/-- Global duplicate-freeness of `d4AllSnowWords` across all $13$ levels, proved conceptually from
within-level matrix injectivity and cross-level Coxeter length on `d4RationalRootSystem`. -/
theorem nodup_d4AllSnowWords : d4AllSnowWords.Nodup := by
  rw [d4AllSnowWords_def, List.nodup_flatMap]
  refine ⟨fun k _ ↦ nodup_wordProd_d4SnowDoubleLevels k, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun k₁ _ k₂ _ hne ↦ ?_
  rw [Function.onFun, List.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨d₁, hd₁, rfl⟩ := List.mem_map.mp hw₁
  obtain ⟨d₂, hd₂, hw_eq⟩ := List.mem_map.mp hw₂
  have hmat_int : d4WordMatrix d₁.word = d4WordMatrix d₂.word := by
    rw [← coe_d4WeylToMatrixHom_wordProd, ← coe_d4WeylToMatrixHom_wordProd, hw_eq]
  have hd₁_inv := mem_d4SnowDoubleLevels_invariant k₁ hd₁
  have hd₂_inv := mem_d4SnowDoubleLevels_invariant k₂ hd₂
  have hrat_mat : (d4SnowElemToRat d₁).matr = (d4SnowElemToRat d₂).matr := by
    change d₁.matr.map (Int.cast : ℤ → ℚ) = d₂.matr.map (Int.cast : ℤ → ℚ)
    rw [hd₁_inv.2.2.1, hd₂_inv.2.2.1, hmat_int]
  have hμ_dom : (fun _ ↦ (1 : ℚ)) ∈
      RootPairing.dominantChamber d4RationalRootSystem d4RationalBase :=
    RootPairing.openDominantChamber_subset_dominantChamber _ _
      (ones_mem_openDominantChamber_rationalRootSystem (.D 4) d4DynkinValid)
  have hr₁ : d4SnowElemToRat d₁ ∈
      weylSnowDoubleLevels d4RationalRootSystem d4RationalBase d4RationalSupportEquiv
        (List.finRange 4) (fun _ ↦ (1 : ℚ)) k₁ := by
    rw [← map_d4SnowElemToRat_d4SnowDoubleLevels k₁]; exact List.mem_map_of_mem hd₁
  have hr₂ : d4SnowElemToRat d₂ ∈
      weylSnowDoubleLevels d4RationalRootSystem d4RationalBase d4RationalSupportEquiv
        (List.finRange 4) (fun _ ↦ (1 : ℚ)) k₂ := by
    rw [← map_d4SnowElemToRat_d4SnowDoubleLevels k₂]; exact List.mem_map_of_mem hd₂
  have hi₁ := mem_weylSnowDoubleLevels_invariant d4RationalRootSystem d4RationalBase
    d4RationalSupportEquiv List.mem_finRange hμ_dom k₁ hr₁
  have hi₂ := mem_weylSnowDoubleLevels_invariant d4RationalRootSystem d4RationalBase
    d4RationalSupportEquiv List.mem_finRange hμ_dom k₂ hr₂
  have hw_rat :
      reindexedWordProd d4RationalRootSystem d4RationalBase d4RationalSupportEquiv d₁.word =
        reindexedWordProd d4RationalRootSystem d4RationalBase d4RationalSupportEquiv d₂.word :=
    weylToMatrixHom_injective d4RationalRootSystem d4RationalBase d4RationalSupportEquiv
      (hi₁.2.2.2.2.2.1.symm.trans (hrat_mat.trans hi₂.2.2.2.2.2.1))
  have hk_eq : k₁ = k₂ := hi₁.2.2.1.symm.trans (hw_rat ▸ hi₂.2.2.1)
  exact hne hk_eq

/-- Exhaustiveness of `d4AllSnowWords`: every element `w : d4RootDatum.weylGroup` appears in
`d4AllSnowWords` (and hence in a unique level `0 ≤ k ≤ 12`). -/
theorem mem_d4AllSnowWords (w : d4RootDatum.weylGroup) : w ∈ d4AllSnowWords := by
  classical
  have hcard : d4AllSnowWords.toFinset.card = Fintype.card d4RootDatum.weylGroup := by
    rw [List.toFinset_card_of_nodup nodup_d4AllSnowWords, length_d4AllSnowWords, card_d4WeylGroup]
  have huniv : d4AllSnowWords.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
  exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ w)

/-! ### Section 3: Single-Pass Inverse Pairing on $D_4$ and Strict Dictionary Bound -/

private def snowMapElem {κ R₁ R₂ M₁ M₂ : Type*} (fw : (κ → R₁) → (κ → R₂)) (f : M₁ → M₂)
    (d : SnowDoubleElem κ R₁ M₁) : SnowDoubleElem κ R₂ M₂ where
  weight := fw d.weight
  word := d.word
  wordInv := d.wordInv
  matr := f d.matr
  matrInv := f d.matrInv

private abbrev snowMapMat {κ R M₁ M₂ : Type*} (f : M₁ → M₂) :
    SnowDoubleElem κ R M₁ → SnowDoubleElem κ R M₂ :=
  snowMapElem id f

private def snowMapState {α β : Type*} (g : α → β) (st : SnowPairingState α) :
    SnowPairingState β where
  dict := st.dict.map g
  pairs := st.pairs.map (Prod.map g g)
  involutions := st.involutions.map g

private lemma snowSinglePassPairing_mapElem {κ R₁ R₂ M₁ M₂ : Type*}
    [DecidableEq M₁] [DecidableEq M₂] (fw : (κ → R₁) → (κ → R₂))
    (f : M₁ → M₂) (L : List (SnowDoubleElem κ R₁ M₁))
    (hinj : ∀ a ∈ L.map SnowDoubleElem.matr ++ L.map SnowDoubleElem.matrInv,
      ∀ b ∈ L.map SnowDoubleElem.matr ++ L.map SnowDoubleElem.matrInv,
        f a = f b → a = b) :
    snowSinglePassPairing (L.map (snowMapElem fw f)) =
      snowMapState (snowMapElem fw f) (snowSinglePassPairing L) := by
  set S := L.map SnowDoubleElem.matr ++ L.map SnowDoubleElem.matrInv
  suffices h : ∀ (suff : List (SnowDoubleElem κ R₁ M₁))
      (st : SnowPairingState (SnowDoubleElem κ R₁ M₁)),
      (∀ d ∈ suff, d.matr ∈ S ∧ d.matrInv ∈ S) →
      (∀ d ∈ st.dict, d.matr ∈ S ∧ d.matrInv ∈ S) →
      (suff.map (snowMapElem fw f)).foldl snowPairingStep (snowMapState (snowMapElem fw f) st) =
        snowMapState (snowMapElem fw f) (suff.foldl snowPairingStep st) by
    refine h L SnowPairingState.empty (fun d hd ↦ ?_)
      (fun _ hd ↦ False.elim (List.not_mem_nil hd))
    exact ⟨List.mem_append.mpr (Or.inl (List.mem_map_of_mem hd)),
      List.mem_append.mpr (Or.inr (List.mem_map_of_mem hd))⟩
  intro suff
  induction suff with
  | nil => intro st _ _; rfl
  | cons elem rest ih =>
    intro st hsuff hdict
    have helemS := hsuff elem List.mem_cons_self
    have hrestS : ∀ d ∈ rest, d.matr ∈ S ∧ d.matrInv ∈ S :=
      fun d hd ↦ hsuff d (List.mem_cons_of_mem elem hd)
    simp only [List.map_cons, List.foldl_cons]
    have hstep : snowPairingStep (snowMapState (snowMapElem fw f) st) (snowMapElem fw f elem) =
        snowMapState (snowMapElem fw f) (snowPairingStep st elem) := by
      have heq_iff : f elem.matr = f elem.matrInv ↔ elem.matr = elem.matrInv :=
        ⟨hinj _ helemS.1 _ helemS.2, congrArg f⟩
      by_cases heq : elem.matr = elem.matrInv
      · have hfeq : (snowMapElem fw f elem).matr = (snowMapElem fw f elem).matrInv :=
          heq_iff.mpr heq
        rw [snowPairingStep_of_eq _ _ hfeq, snowPairingStep_of_eq _ _ heq]
        simp [snowMapState, List.map_append]
      · have hfne : (snowMapElem fw f elem).matr ≠ (snowMapElem fw f elem).matrInv :=
          fun hf ↦ heq (heq_iff.mp hf)
        change (if (snowMapElem fw f elem).matr = (snowMapElem fw f elem).matrInv then _ else _) =
          snowMapState (snowMapElem fw f) (if elem.matr = elem.matrInv then _ else _)
        rw [ite_eq_right hfne, ite_eq_right heq]
        dsimp only [snowMapState]
        have hpred : ∀ d ∈ st.dict,
            ((snowMapElem fw f d).matr == (snowMapElem fw f elem).matrInv) =
              (d.matr == elem.matrInv) := by
          intro d hd
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq, snowMapElem]
          exact ⟨hinj _ (hdict d hd).1 _ helemS.2, congrArg f⟩
        have hfind_aux : ∀ (ds : List (SnowDoubleElem κ R₁ M₁)),
            (∀ d ∈ ds, ((snowMapElem fw f d).matr == (snowMapElem fw f elem).matrInv) =
              (d.matr == elem.matrInv)) →
            (ds.map (snowMapElem fw f)).find?
              (fun d ↦ d.matr == (snowMapElem fw f elem).matrInv) =
              (ds.find? (fun d ↦ d.matr == elem.matrInv)).map (snowMapElem fw f) := by
          intro ds hp
          induction ds with
          | nil => rfl
          | cons a rest_d ihd =>
            have ha := hp a List.mem_cons_self
            simp only [List.map_cons, List.find?_cons, ha]
            cases a.matr == elem.matrInv
            · exact ihd fun d hd ↦ hp d (List.mem_cons_of_mem a hd)
            · rfl
        rw [hfind_aux st.dict hpred]
        cases hopt : st.dict.find? (fun d ↦ d.matr == elem.matrInv) with
        | none =>
          simp [List.map_append]
        | some partner =>
          have hfilt : (st.dict.map (snowMapElem fw f)).filter
              (fun d ↦ !(d.matr == (snowMapElem fw f elem).matrInv)) =
              (st.dict.filter (fun d ↦ !(d.matr == elem.matrInv))).map (snowMapElem fw f) := by
            rw [List.filter_map]
            congr 1
            refine List.filter_congr fun d hd ↦ ?_
            simp [Function.comp_apply, hpred d hd]
          simp [hfilt, List.map_append]
    have hdict' : ∀ d ∈ (snowPairingStep st elem).dict, d.matr ∈ S ∧ d.matrInv ∈ S := by
      intro d hd
      by_cases heq : elem.matr = elem.matrInv
      · rw [snowPairingStep_of_eq _ _ heq] at hd
        exact hdict d hd
      · change d ∈ SnowPairingState.dict (if elem.matr = elem.matrInv then _ else _) at hd
        rw [ite_eq_right heq] at hd
        cases hopt : st.dict.find? (fun x ↦ x.matr == elem.matrInv) with
        | none =>
          rw [hopt] at hd
          simp only [List.mem_append, List.mem_singleton] at hd
          rcases hd with hd | rfl
          · exact hdict d hd
          · exact helemS
        | some partner =>
          rw [hopt] at hd
          exact hdict d (List.mem_filter.mp hd).1
    rw [hstep]
    exact ih _ hrestS hdict'

private lemma snowSinglePassPairing_mapMat {κ R M₁ M₂ : Type*} [DecidableEq M₁] [DecidableEq M₂]
    (f : M₁ → M₂) (L : List (SnowDoubleElem κ R M₁))
    (hinj : ∀ a ∈ L.map SnowDoubleElem.matr ++ L.map SnowDoubleElem.matrInv,
      ∀ b ∈ L.map SnowDoubleElem.matr ++ L.map SnowDoubleElem.matrInv,
        f a = f b → a = b) :
    snowSinglePassPairing (L.map (snowMapMat f)) =
      snowMapState (snowMapMat f) (snowSinglePassPairing L) :=
  snowSinglePassPairing_mapElem id f L hinj

private def d4SignedDoubleLevels (k : ℕ) :
    List (SnowDoubleElem (Fin 4) ℤ (SignedPerm 4)) :=
  snowDoubleLevels d4CartanMatrix d4SignedPermGen (List.finRange 4) (fun _ ↦ 1) k

private def d4SignedKey (g : SignedPerm 4) : ℤ × ℤ × ℤ × ℤ :=
  (g.signedVal 0, g.signedVal 1, g.signedVal 2, g.signedVal 3)

private lemma d4SignedKey_injective : Injective d4SignedKey := by
  intro a b h
  simp only [d4SignedKey, Prod.mk.injEq] at h
  apply SignedPerm.eq_of_forall_signedVal
  intro i
  fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2]

private lemma coe_d4WeylEquivTypeD_d4WordProd (ω : List (Fin 4)) :
    (d4WeylEquivTypeD (d4WordProd ω) : SignedPerm 4) = (ω.map d4SignedPermGen).prod := by
  induction ω with
  | nil => simp
  | cons i l ih =>
    rw [d4WordProd_cons, map_mul, Subgroup.coe_mul, d4WeylEquivTypeD_simpleRefl, coe_d4TypeDGen,
      List.map_cons, List.prod_cons, ih]

private lemma d4Pairing_eq_fast (k : ℕ) :
    (snowSinglePassPairing (d4SnowDoubleLevels k)).involutions.map SnowDoubleElem.word =
      (snowSinglePassPairing
        ((d4SignedDoubleLevels k).map (snowMapMat d4SignedKey))).involutions.map
          SnowDoubleElem.word ∧
    (snowSinglePassPairing (d4SnowDoubleLevels k)).pairs.map
        (fun p ↦ (p.1.word, p.2.word)) =
      (snowSinglePassPairing
        ((d4SignedDoubleLevels k).map (snowMapMat d4SignedKey))).pairs.map
          (fun p ↦ (p.1.word, p.2.word)) := by
  classical
  let toMat : SignedPerm 4 → Matrix (Fin 4) (Fin 4) ℤ := fun g ↦
    if hg : g ∈ SignedPerm.typeDSubgroup 4 then
      (d4WeylToMatrixHom (d4WeylEquivTypeD.symm ⟨g, hg⟩) : Matrix (Fin 4) (Fin 4) ℤ)
    else 0
  have htoMat_word : ∀ ω : List (Fin 4),
      toMat (ω.map d4SignedPermGen).prod = d4WordMatrix ω := by
    intro ω
    have hmem : (ω.map d4SignedPermGen).prod ∈ SignedPerm.typeDSubgroup 4 := by
      rw [← coe_d4WeylEquivTypeD_d4WordProd]
      exact (d4WeylEquivTypeD (d4WordProd ω)).2
    have hsub : (⟨(ω.map d4SignedPermGen).prod, hmem⟩ : SignedPerm.typeDSubgroup 4) =
        d4WeylEquivTypeD (d4WordProd ω) :=
      Subtype.ext (coe_d4WeylEquivTypeD_d4WordProd ω).symm
    simp only [toMat, dite_eq_left hmem, hsub, MulEquiv.symm_apply_apply,
      coe_d4WeylToMatrixHom_wordProd]
  let Rel : SnowDoubleElem (Fin 4) ℤ (SignedPerm 4) →
      SnowDoubleElem (Fin 4) ℤ (Matrix (Fin 4) (Fin 4) ℤ) → Prop :=
    fun s d ↦ s.weight = d.weight ∧ s.word = d.word ∧ s.wordInv = d.wordInv ∧
      s.matr = (d.word.map d4SignedPermGen).prod ∧
      s.matrInv = (d.word.reverse.map d4SignedPermGen).prod ∧
      d.matr = d4WordMatrix d.word ∧ d.matrInv = d4WordMatrix d.word.reverse
  have hrel_append : ∀ {xs₁ ys₁} {xs₂ ys₂},
      List.Forall₂ Rel xs₁ ys₁ → List.Forall₂ Rel xs₂ ys₂ →
        List.Forall₂ Rel (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
    intro xs₁ ys₁ xs₂ ys₂ h₁ h₂
    induction h₁ with
    | nil => exact h₂
    | cons hhd _ ih_app => exact List.Forall₂.cons hhd ih_app
  have hstep_rel : ∀ (ls : List (SnowDoubleElem (Fin 4) ℤ (SignedPerm 4)))
      (ld : List (SnowDoubleElem (Fin 4) ℤ (Matrix (Fin 4) (Fin 4) ℤ))),
      List.Forall₂ Rel ls ld →
      List.Forall₂ Rel
        (snowDoubleNextLevel d4CartanMatrix d4SignedPermGen (List.finRange 4) ls)
        (snowDoubleNextLevel d4CartanMatrix d4ReflMatrix (List.finRange 4) ld) := by
    intro ls ld hrel
    induction hrel with
    | nil => exact List.Forall₂.nil
    | @cons s d ls' ld' hsd _ ih_list =>
      change List.Forall₂ Rel (_ ++ _) (_ ++ _)
      refine hrel_append ?_ ih_list
      dsimp only
      rw [hsd.1]
      set ps := (List.finRange 4).filter
        fun p ↦ snowAcceptsCoord d4CartanMatrix (List.finRange 4) d.weight p
      induction ps with
      | nil => exact List.Forall₂.nil
      | cons p rest ihp =>
        refine List.Forall₂.cons ?_ ihp
        refine ⟨congrArg (snowCoordReflect d4CartanMatrix p) hsd.1,
          congrArg (p :: ·) hsd.2.1, congrArg (· ++ [p]) hsd.2.2.1, ?_, ?_, ?_, ?_⟩
        · change d4SignedPermGen p * s.matr = ((p :: d.word).map d4SignedPermGen).prod
          rw [hsd.2.2.2.1, List.map_cons, List.prod_cons]
        · change s.matrInv * d4SignedPermGen p =
            ((p :: d.word).reverse.map d4SignedPermGen).prod
          rw [hsd.2.2.2.2.1, List.reverse_cons, List.map_append, List.prod_append,
            List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        · change d4ReflMatrix p * d.matr = d4WordMatrix (p :: d.word)
          rw [hsd.2.2.2.2.2.1, d4WordMatrix_cons]
        · change d.matrInv * d4ReflMatrix p = d4WordMatrix (p :: d.word).reverse
          rw [hsd.2.2.2.2.2.2, List.reverse_cons, d4WordMatrix_append, d4WordMatrix_cons,
            d4WordMatrix_nil, mul_one]
  have haux : ∀ n : ℕ, List.Forall₂ Rel (d4SignedDoubleLevels n) (d4SnowDoubleLevels n) := by
    intro n
    rw [d4SnowDoubleLevels_def]
    induction n with
    | zero =>
      exact List.Forall₂.cons
        ⟨rfl, rfl, rfl, rfl, rfl, d4WordMatrix_nil.symm, d4WordMatrix_nil.symm⟩
        List.Forall₂.nil
    | succ n ihn => exact hstep_rel _ _ ihn
  have hmap_of_rel : ∀ (ls : List (SnowDoubleElem (Fin 4) ℤ (SignedPerm 4)))
      (ld : List (SnowDoubleElem (Fin 4) ℤ (Matrix (Fin 4) (Fin 4) ℤ))),
      List.Forall₂ Rel ls ld → ls.map (snowMapMat toMat) = ld := by
    intro ls ld hrel
    induction hrel with
    | nil => rfl
    | @cons s d ls' ld' hsd _ ih_f =>
      simp only [List.map_cons, ih_f, List.cons.injEq, and_true]
      refine SnowDoubleElem.ext hsd.1 hsd.2.1 hsd.2.2.1 ?_ ?_
      · change toMat s.matr = d.matr
        rw [hsd.2.2.2.1, htoMat_word, hsd.2.2.2.2.2.1]
      · change toMat s.matrInv = d.matrInv
        rw [hsd.2.2.2.2.1, htoMat_word, hsd.2.2.2.2.2.2]
  have hmap_levels : (d4SignedDoubleLevels k).map (snowMapMat toMat) = d4SnowDoubleLevels k :=
    hmap_of_rel _ _ (haux k)
  have hrefl_s : ∀ p : Fin 4, d4SignedPermGen p * d4SignedPermGen p = 1 := by
    intro p
    rw [← coe_d4TypeDGen, ← d4WeylEquivTypeD_simpleRefl, ← Subgroup.coe_mul, ← map_mul,
      d4SimpleRefl_mul_self, map_one, Subgroup.coe_one]
  have hmem_typeD : ∀ g ∈ (d4SignedDoubleLevels k).map SnowDoubleElem.matr ++
      (d4SignedDoubleLevels k).map SnowDoubleElem.matrInv,
      g ∈ SignedPerm.typeDSubgroup 4 := by
    intro g hg
    simp only [List.mem_append, List.mem_map] at hg
    rcases hg with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · have halg := mem_snowDoubleLevels_alg_invariant d4CartanMatrix d4SignedPermGen
        (List.finRange 4) (fun _ ↦ 1) hrefl_s k s hs
      rw [halg.2.2.1, ← coe_d4WeylEquivTypeD_d4WordProd]
      exact (d4WeylEquivTypeD (d4WordProd s.word)).2
    · have halg := mem_snowDoubleLevels_alg_invariant d4CartanMatrix d4SignedPermGen
        (List.finRange 4) (fun _ ↦ 1) hrefl_s k s hs
      rw [halg.2.2.2.1, ← coe_d4WeylEquivTypeD_d4WordProd]
      exact (d4WeylEquivTypeD (d4WordProd s.wordInv)).2
  have hinj_toMat : ∀ a ∈ (d4SignedDoubleLevels k).map SnowDoubleElem.matr ++
      (d4SignedDoubleLevels k).map SnowDoubleElem.matrInv,
      ∀ b ∈ (d4SignedDoubleLevels k).map SnowDoubleElem.matr ++
        (d4SignedDoubleLevels k).map SnowDoubleElem.matrInv,
        toMat a = toMat b → a = b := by
    intro a ha b hb hab
    have haD := hmem_typeD a ha
    have hbD := hmem_typeD b hb
    simp only [toMat, dite_eq_left haD, dite_eq_left hbD] at hab
    have hgl : d4WeylToMatrixHom (d4WeylEquivTypeD.symm ⟨a, haD⟩) =
        d4WeylToMatrixHom (d4WeylEquivTypeD.symm ⟨b, hbD⟩) := Units.ext hab
    have hsub := d4WeylEquivTypeD.symm.injective (d4WeylToMatrixHom_injective hgl)
    exact congrArg Subtype.val hsub
  have hinj_key : ∀ a ∈ (d4SignedDoubleLevels k).map SnowDoubleElem.matr ++
      (d4SignedDoubleLevels k).map SnowDoubleElem.matrInv,
      ∀ b ∈ (d4SignedDoubleLevels k).map SnowDoubleElem.matr ++
        (d4SignedDoubleLevels k).map SnowDoubleElem.matrInv,
        d4SignedKey a = d4SignedKey b → a = b :=
    fun _ _ _ _ h ↦ d4SignedKey_injective h
  rw [← hmap_levels, snowSinglePassPairing_mapMat toMat _ hinj_toMat,
    snowSinglePassPairing_mapMat d4SignedKey _ hinj_key]
  simp [snowMapState, List.map_map, Function.comp_def, snowMapElem]

private lemma d4PairingLengths_eq_fast (k : ℕ) :
    (snowSinglePassPairing (d4SnowDoubleLevels k)).involutions.length =
      (snowSinglePassPairing
        ((d4SignedDoubleLevels k).map (snowMapMat d4SignedKey))).involutions.length ∧
    (snowSinglePassPairing (d4SnowDoubleLevels k)).pairs.length =
      (snowSinglePassPairing
        ((d4SignedDoubleLevels k).map (snowMapMat d4SignedKey))).pairs.length := by
  have h := d4Pairing_eq_fast k
  have h1 := congrArg List.length h.1
  have h2 := congrArg List.length h.2
  simp only [List.length_map] at h1 h2
  exact ⟨h1, h2⟩

/-- At every level `k`, executing `snowSinglePassPairing` on `d4SnowDoubleLevels k` leaves an
empty waiting dictionary (`st.dict = []`). -/
@[simp]
theorem dict_snowSinglePassPairing_d4SnowDoubleLevels (k : ℕ) :
    (snowSinglePassPairing (d4SnowDoubleLevels k)).dict = [] := by
  have hμ := ones_mem_openDominantChamber_rationalRootSystem (.D 4) d4DynkinValid
  have hspec := snowSinglePassPairing_weylSnowDoubleLevels_spec d4RationalRootSystem d4RationalBase
    d4RationalSupportEquiv (List.nodup_finRange 4) List.mem_finRange hμ k
  have hd := hspec.1
  change (snowSinglePassPairing
    (weylSnowDoubleLevels d4RationalRootSystem d4RationalBase d4RationalSupportEquiv
      (List.finRange 4) (fun _ ↦ (1 : ℚ)) k)).dict = [] at hd
  rw [← map_d4SnowElemToRat_d4SnowDoubleLevels k] at hd
  have hrat : d4SnowElemToRat = snowMapElem (fun (y : Fin 4 → ℤ) i ↦ (y i : ℚ))
      (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M.map (Int.cast : ℤ → ℚ)) :=
    funext fun d ↦ d4SnowElemToRat_def d
  rw [hrat, snowSinglePassPairing_mapElem _ _ _ (fun a _ b _ hab ↦ by
    ext r c; exact Int.cast_injective (congrFun (congrFun hab r) c))] at hd
  simpa [snowMapState] using hd

/-- Exact involution counts (`w² = 1`) across levels `0..12` of $W(D_4)$:
`[1, 4, 3, 4, 3, 4, 6, 4, 3, 4, 3, 4, 1]`. -/
theorem map_involutions_length_d4SnowDoubleLevels :
    (List.range 13).map
      (fun k ↦ (snowSinglePassPairing (d4SnowDoubleLevels k)).involutions.length) =
      [1, 4, 3, 4, 3, 4, 6, 4, 3, 4, 3, 4, 1] := by
  have hcongr : (List.range 13).map
      (fun k ↦ (snowSinglePassPairing (d4SnowDoubleLevels k)).involutions.length) =
      (List.range 13).map (fun k ↦
        (snowSinglePassPairing
          ((d4SignedDoubleLevels k).map (snowMapMat d4SignedKey))).involutions.length) :=
    List.map_congr_left fun k _ ↦ (d4PairingLengths_eq_fast k).1
  rw [hcongr]
  decide

/-- The total number of self-inverse elements (`w² = 1`) across all $13$ levels of $W(D_4)$ is
`44` (`1` identity element + `43` elements of order `2`). -/
theorem sum_involutions_length_d4SnowDoubleLevels :
    ((List.range 13).map
      (fun k ↦ (snowSinglePassPairing (d4SnowDoubleLevels k)).involutions.length)).sum = 44 := by
  rw [map_involutions_length_d4SnowDoubleLevels]
  decide

/-- Consistency with the element-order partition of `d4RootDatum.weylGroup`: the subtype of
self-inverse elements (`w ^ 2 = 1`) has cardinality `1 + 43 = 44`. -/
theorem natCard_d4WeylGroup_sq_eq_one :
    Nat.card {w : d4RootDatum.weylGroup // w ^ 2 = 1} = 44 := by
  classical
  have hsplit : Finset.univ.filter (fun w : d4RootDatum.weylGroup ↦ w ^ 2 = 1) =
      Finset.univ.filter (fun w : d4RootDatum.weylGroup ↦ orderOf w = 1) ∪
        Finset.univ.filter (fun w : d4RootDatum.weylGroup ↦ orderOf w = 2) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hsq
      have hdvd : orderOf w ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
      have hpos : 0 < orderOf w := orderOf_pos w
      have hle : orderOf w ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      interval_cases orderOf w <;> simp_all
    · rintro (h1 | h2)
      · rw [orderOf_eq_one_iff.mp h1, one_pow]
      · rw [← h2, pow_orderOf_eq_one]
  have hdisj : Disjoint
      (Finset.univ.filter (fun w : d4RootDatum.weylGroup ↦ orderOf w = 1))
      (Finset.univ.filter (fun w : d4RootDatum.weylGroup ↦ orderOf w = 2)) := by
    rw [Finset.disjoint_filter]
    intro w _ h1 h2
    omega
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hsplit, Finset.card_union_of_disjoint hdisj,
    ← Fintype.card_subtype, ← Fintype.card_subtype,
    card_d4WeylGroup_orderOf_eq_one, card_d4WeylGroup_orderOf_eq_two]

/-- Exact counts of non-involution inverse pairs `{w, w⁻¹}` across levels `0..12` of $W(D_4)$:
`[0, 0, 3, 6, 10, 12, 12, 12, 10, 6, 3, 0, 0]`. -/
theorem map_pairs_length_d4SnowDoubleLevels :
    (List.range 13).map
      (fun k ↦ (snowSinglePassPairing (d4SnowDoubleLevels k)).pairs.length) =
      [0, 0, 3, 6, 10, 12, 12, 12, 10, 6, 3, 0, 0] := by
  have hcongr : (List.range 13).map
      (fun k ↦ (snowSinglePassPairing (d4SnowDoubleLevels k)).pairs.length) =
      (List.range 13).map (fun k ↦
        (snowSinglePassPairing
          ((d4SignedDoubleLevels k).map (snowMapMat d4SignedKey))).pairs.length) :=
    List.map_congr_left fun k _ ↦ (d4PairingLengths_eq_fast k).2
  rw [hcongr]
  decide

/-- The total number of non-involution inverse pairs across all levels of $W(D_4)$ is `74`
(`44 + 2 * 74 = 192`). -/
theorem sum_pairs_length_d4SnowDoubleLevels :
    ((List.range 13).map
      (fun k ↦ (snowSinglePassPairing (d4SnowDoubleLevels k)).pairs.length)).sum = 74 := by
  rw [map_pairs_length_d4SnowDoubleLevels]
  decide

/-- **Strict dictionary inequality across every nonempty level of $W(D_4)$**: for all `k < 13`,
because every level `0 ≤ k ≤ 12` of $W(D_4)$ contains at least one involution (`ω₂ ≥ 1`), the
number `δ` of dictionary entries (inverse pairs) satisfies the strict inequality `2 * δ < ν`. -/
theorem two_mul_pairs_lt_length_d4SnowDoubleLevels {k : ℕ} (hk : k < 13) :
    2 * (snowSinglePassPairing (d4SnowDoubleLevels k)).pairs.length <
      (d4SnowDoubleLevels k).length := by
  have hp : some (snowSinglePassPairing (d4SnowDoubleLevels k)).pairs.length =
      ([0, 0, 3, 6, 10, 12, 12, 12, 10, 6, 3, 0, 0] : List ℕ)[k]? := by
    have h := congrArg (fun L : List ℕ ↦ L[k]?) map_pairs_length_d4SnowDoubleLevels
    simpa [hk] using h
  have hl : some (d4SnowDoubleLevels k).length = d4SnowLevelSizes[k]? := by
    have h := congrArg (fun L : List ℕ ↦ L[k]?) map_length_d4SnowDoubleLevels
    simpa [hk] using h
  rw [d4SnowLevelSizes_def] at hl
  interval_cases k
  all_goals
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hp hl
    omega

/-! ### Section 4: Explicit Level Tables ($0, 1, 2, 11, 12$) and the $s_2 s_4$ Matrix Witness -/

private lemma eq_of_map_ofFn {L₁ L₂ : List (Fin 4 → ℤ)}
    (h : L₁.map List.ofFn = L₂.map List.ofFn) : L₁ = L₂ :=
  List.map_injective_iff.mpr List.ofFn_injective h

private lemma map_matr_d4SnowDoubleLevels_eq (k : ℕ) :
    (d4SnowDoubleLevels k).map SnowDoubleElem.matr =
      ((d4SnowDoubleLevels k).map SnowDoubleElem.word).map d4WordMatrix := by
  rw [List.map_map]
  exact List.map_congr_left fun d hd ↦ (mem_d4SnowDoubleLevels_invariant k hd).2.2.1

/-- Level `0` of `d4SnowDoubleLevels` consists of the single identity record with starting weight
`fun _ ↦ 1`, empty word `[]`, and identity matrix `1`. -/
@[simp]
theorem d4SnowDoubleLevels_zero :
    d4SnowDoubleLevels 0 = [snowInitialElem (fun _ ↦ 1)] :=
  d4SnowDoubleLevels_def 0

/-- Level `1` of `d4SnowDoubleLevels` produces the four simple-reflection words
`[[0], [1], [2], [3]]` (`s₁, s₂, s₃, s₄`). -/
theorem d4SnowDoubleLevels_one_words :
    (d4SnowDoubleLevels 1).map SnowDoubleElem.word = [[0], [1], [2], [3]] := by
  rw [d4SnowDoubleLevels_def]
  decide

/-- Level `1` of `d4SnowDoubleLevels` produces the four reflected fundamental-weight vectors
`![-1, 2, 1, 1]`, `![2, -1, 2, 2]`, `![1, 2, -1, 1]`, and `![1, 2, 1, -1]`. -/
theorem d4SnowDoubleLevels_one_weights :
    (d4SnowDoubleLevels 1).map SnowDoubleElem.weight =
      [![-1, 2, 1, 1], ![2, -1, 2, 2], ![1, 2, -1, 1], ![1, 2, 1, -1]] := by
  apply eq_of_map_ofFn
  rw [d4SnowDoubleLevels_def]
  decide

/-- Level `1` of `d4SnowDoubleLevels` produces the four generator reflection matrices
`d4ReflMatrix 0..3`. -/
theorem d4SnowDoubleLevels_one_matrices :
    (d4SnowDoubleLevels 1).map SnowDoubleElem.matr =
      [d4ReflMatrix 0, d4ReflMatrix 1, d4ReflMatrix 2, d4ReflMatrix 3] := by
  rw [map_matr_d4SnowDoubleLevels_eq 1, d4SnowDoubleLevels_one_words]
  simp

/-- The nine reduced words produced at level `2` of `d4SnowDoubleLevels` in exact traversal order
(`n = 0..8`: `s₂s₁, s₃s₁, s₄s₁, s₁s₂, s₃s₂, s₄s₂, s₂s₃, s₄s₃, s₂s₄`). -/
def d4Level2ExpectedWords : List (List (Fin 4)) :=
  [[1, 0], [2, 0], [3, 0], [0, 1], [2, 1], [3, 1], [1, 2], [3, 2], [1, 3]]

/-- Definitional unfolding of `d4Level2ExpectedWords`. -/
lemma d4Level2ExpectedWords_def :
    d4Level2ExpectedWords =
      [[1, 0], [2, 0], [3, 0], [0, 1], [2, 1], [3, 1], [1, 2], [3, 2], [1, 3]] := (rfl)

/-- The nine fundamental-weight coordinate vectors produced at level `2` of `d4SnowDoubleLevels`. -/
def d4Level2ExpectedWeights : List (Fin 4 → ℤ) :=
  [![1, -2, 3, 3], ![-1, 3, -1, 1], ![-1, 3, 1, -1], ![-2, 1, 2, 2], ![2, 1, -2, 2],
   ![2, 1, 2, -2], ![3, -2, 1, 3], ![1, 3, -1, -1], ![3, -2, 3, 1]]

/-- Definitional unfolding of `d4Level2ExpectedWeights`. -/
lemma d4Level2ExpectedWeights_def :
    d4Level2ExpectedWeights =
      [![1, -2, 3, 3], ![-1, 3, -1, 1], ![-1, 3, 1, -1], ![-2, 1, 2, 2], ![2, 1, -2, 2],
       ![2, 1, 2, -2], ![3, -2, 1, 3], ![1, 3, -1, -1], ![3, -2, 3, 1]] := (rfl)

/-- The nine $4 \times 4$ integral representation matrices at level `2` (`n = 0..8`) in the
simple-root basis. -/
def d4Level2ExpectedMatrix : Fin 9 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => Matrix.of ![![-1, 1, 0, 0], ![-1, 0, 1, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  | 1 => Matrix.of ![![-1, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, -1, 0], ![0, 0, 0, 1]]
  | 2 => Matrix.of ![![-1, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, -1]]
  | 3 => Matrix.of ![![0, -1, 1, 1], ![1, -1, 1, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  | 4 => Matrix.of ![![1, 0, 0, 0], ![1, -1, 1, 1], ![1, -1, 0, 1], ![0, 0, 0, 1]]
  | 5 => Matrix.of ![![1, 0, 0, 0], ![1, -1, 1, 1], ![0, 0, 1, 0], ![1, -1, 1, 0]]
  | 6 => Matrix.of ![![1, 0, 0, 0], ![1, 0, -1, 1], ![0, 1, -1, 0], ![0, 0, 0, 1]]
  | 7 => Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 1, -1, 0], ![0, 1, 0, -1]]
  | 8 => Matrix.of ![![1, 0, 0, 0], ![1, 0, 1, -1], ![0, 0, 1, 0], ![0, 1, 0, -1]]

/-- Certification of the nine reduced words of `d4SnowDoubleLevels 2`. -/
theorem d4SnowDoubleLevels_two_words :
    (d4SnowDoubleLevels 2).map SnowDoubleElem.word = d4Level2ExpectedWords := by
  rw [d4SnowDoubleLevels_def, d4Level2ExpectedWords_def]
  decide

/-- Certification of the nine weight vectors of `d4SnowDoubleLevels 2`. -/
theorem d4SnowDoubleLevels_two_weights :
    (d4SnowDoubleLevels 2).map SnowDoubleElem.weight = d4Level2ExpectedWeights := by
  apply eq_of_map_ofFn
  rw [d4SnowDoubleLevels_def, d4Level2ExpectedWeights_def]
  decide

/-- Certification of the nine $4 \times 4$ matrices of `d4SnowDoubleLevels 2`. -/
theorem d4SnowDoubleLevels_two_matrices :
    (d4SnowDoubleLevels 2).map SnowDoubleElem.matr =
      (List.finRange 9).map d4Level2ExpectedMatrix := by
  rw [map_matr_d4SnowDoubleLevels_eq 2, d4SnowDoubleLevels_two_words, d4Level2ExpectedWords_def]
  have hmat : ∀ (M₁ M₂ : Matrix (Fin 4) (Fin 4) ℤ),
      List.ofFn (fun r ↦ List.ofFn (M₁ r)) = List.ofFn (fun r ↦ List.ofFn (M₂ r)) → M₁ = M₂ := by
    intro M₁ M₂ h
    have hrow := List.ofFn_injective h
    ext r c
    exact congrFun (List.ofFn_injective (congrFun hrow r)) c
  apply List.map_injective_iff.mpr hmat
  decide

/-- Certification of single-pass inverse pairing on `d4SnowDoubleLevels 2`: three involutions at
indices `1, 2, 7` (`[2, 0], [3, 0], [3, 2]`) and three non-involution inverse pairs at index pairs
`(0, 3), (4, 6), (5, 8)` (`([1, 0], [0, 1])`, `([2, 1], [1, 2])`, `([3, 1], [1, 3])`). -/
theorem d4SnowDoubleLevels_two_pairing :
    (snowSinglePassPairing (d4SnowDoubleLevels 2)).involutions.map SnowDoubleElem.word =
        [[2, 0], [3, 0], [3, 2]] ∧
      (snowSinglePassPairing (d4SnowDoubleLevels 2)).pairs.map (fun p ↦ (p.1.word, p.2.word)) =
        [([1, 0], [0, 1]), ([2, 1], [1, 2]), ([3, 1], [1, 3])] := by
  rw [(d4Pairing_eq_fast 2).1, (d4Pairing_eq_fast 2).2]
  exact ⟨by decide, by decide⟩

/-- The $4 \times 4$ integral matrix printed for level-$2$ element $8$ ($s_2 s_4$) in the manual
LaTeX table: rows `[1, 0, 0, 0]`, `[1, 0, -1, 1]`, `[0, 0, -1, 0]`, `[0, 1, 0, 1]`. -/
def d4PrintedTable53S2S4Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun r c : Fin 4 ↦
    match r, c with
    | 0, 0 => 1 | 0, _ => 0
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => -1 | 1, 3 => 1
    | 2, 2 => -1 | 2, _ => 0
    | 3, 1 => 1 | 3, 3 => 1 | 3, _ => 0

/-- Definitional entry formula for `d4PrintedTable53S2S4Matrix`. -/
lemma d4PrintedTable53S2S4Matrix_def :
    d4PrintedTable53S2S4Matrix =
      Matrix.of fun r c : Fin 4 ↦
        match r, c with
        | 0, 0 => 1 | 0, _ => 0
        | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => -1 | 1, 3 => 1
        | 2, 2 => -1 | 2, _ => 0
        | 3, 1 => 1 | 3, 3 => 1 | 3, _ => 0 := (rfl)

/-- The true matrix `d4WordMatrix [1, 3]` of $s_2 s_4$ equals `d4Level2ExpectedMatrix 8` and
differs from `d4PrintedTable53S2S4Matrix`. -/
theorem d4WordMatrix_s2_s4_ne_printed :
    d4WordMatrix [1, 3] = d4Level2ExpectedMatrix 8 ∧
      d4WordMatrix [1, 3] ≠ d4PrintedTable53S2S4Matrix := by
  refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> decide, fun h ↦ ?_⟩
  have h12 := congrFun (congrFun h 1) 2
  revert h12
  decide

/-- Because $s_2$ and $s_4$ are joined by a single edge in $D_4$, the true matrix
`d4WordMatrix [1, 3]` of $s_2 s_4$ has cube equal to `1`. -/
theorem d4WordMatrix_s2_s4_pow_three : d4WordMatrix [1, 3] ^ 3 = 1 := by
  rw [pow_three]
  ext r c; fin_cases r <;> fin_cases c <;> decide

/-- Formal erratum witness: `d4PrintedTable53S2S4Matrix` fails the order-$3$ relation
`M ^ 3 = 1` (its `(3, 3)` entry in `M ^ 3` is `3 ≠ 1`). -/
theorem d4PrintedTable53S2S4Matrix_pow_three_ne_one :
    d4PrintedTable53S2S4Matrix ^ 3 ≠ 1 := by
  intro h
  have h33 := congrFun (congrFun h 3) 3
  rw [pow_three] at h33
  revert h33
  decide

/-- Formal erratum witness: multiplying `d4PrintedTable53S2S4Matrix` by the level-$2$ inverse
element $5$ (`d4WordMatrix [3, 1]`, i.e., $s_4 s_2$) does not yield `1`, whereas
`d4WordMatrix [1, 3] * d4WordMatrix [3, 1] = 1`. -/
theorem d4PrintedTable53S2S4Matrix_mul_s4_s2_ne_one :
    d4WordMatrix [1, 3] * d4WordMatrix [3, 1] = 1 ∧
      d4PrintedTable53S2S4Matrix * d4WordMatrix [3, 1] ≠ 1 := by
  refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> decide, fun h ↦ ?_⟩
  have h22 := congrFun (congrFun h 2) 2
  revert h22
  decide

/-- Level `11` of `d4SnowDoubleLevels` consists of the four reduced words of length `11`:
`[2, 1, 3, 2, 1, 0, 1, 3, 2, 1, 0]`, `[3, 1, 3, 2, 1, 0, 1, 3, 2, 1, 0]`,
`[3, 2, 1, 3, 2, 0, 1, 3, 2, 1, 0]`, and `[3, 2, 1, 3, 2, 1, 0, 1, 3, 2, 1]`. -/
theorem d4SnowDoubleLevels_eleven_words :
    (d4SnowDoubleLevels 11).map SnowDoubleElem.word =
      [[2, 1, 3, 2, 1, 0, 1, 3, 2, 1, 0],
       [3, 1, 3, 2, 1, 0, 1, 3, 2, 1, 0],
       [3, 2, 1, 3, 2, 0, 1, 3, 2, 1, 0],
       [3, 2, 1, 3, 2, 1, 0, 1, 3, 2, 1]] := by
  rw [d4SnowDoubleLevels_def]
  decide

/-- Level `11` of `d4SnowDoubleLevels` produces the four weights
`![-1, -2, -1, 1]`, `![-1, -2, 1, -1]`, `![-2, 1, -2, -2]`, and `![1, -2, -1, -1]`. -/
theorem d4SnowDoubleLevels_eleven_weights :
    (d4SnowDoubleLevels 11).map SnowDoubleElem.weight =
      [![-1, -2, -1, 1], ![-1, -2, 1, -1], ![-2, 1, -2, -2], ![1, -2, -1, -1]] := by
  apply eq_of_map_ofFn
  rw [d4SnowDoubleLevels_def]
  decide

/-- All four elements at level `11` of `d4SnowDoubleLevels` are self-inverse involutions. -/
theorem d4SnowDoubleLevels_eleven_pairing :
    (snowSinglePassPairing (d4SnowDoubleLevels 11)).involutions.map SnowDoubleElem.word =
        (d4SnowDoubleLevels 11).map SnowDoubleElem.word ∧
      (snowSinglePassPairing (d4SnowDoubleLevels 11)).pairs = [] := by
  refine ⟨?_, List.eq_nil_iff_length_eq_zero.mpr ?_⟩
  · rw [(d4Pairing_eq_fast 11).1, d4SnowDoubleLevels_eleven_words]
    decide
  · rw [(d4PairingLengths_eq_fast 11).2]
    decide

/-- Level `12` (the unique top level) of `d4SnowDoubleLevels` consists of the single longest
element record with reduced word `[3, 2, 1, 3, 2, 1, 0, 1, 3, 2, 1, 0]`, weight `![-1, -1, -1, -1]`,
and matrix `-1`. -/
theorem d4SnowDoubleLevels_twelve :
    (d4SnowDoubleLevels 12).map SnowDoubleElem.word =
        [[3, 2, 1, 3, 2, 1, 0, 1, 3, 2, 1, 0]] ∧
      (d4SnowDoubleLevels 12).map SnowDoubleElem.weight = [![-1, -1, -1, -1]] ∧
      (d4SnowDoubleLevels 12).map SnowDoubleElem.matr = [-1] := by
  have hw : (d4SnowDoubleLevels 12).map SnowDoubleElem.word =
      [[3, 2, 1, 3, 2, 1, 0, 1, 3, 2, 1, 0]] := by
    rw [d4SnowDoubleLevels_def]
    decide
  have hwt : (d4SnowDoubleLevels 12).map SnowDoubleElem.weight = [![-1, -1, -1, -1]] := by
    apply eq_of_map_ofFn
    rw [d4SnowDoubleLevels_def]
    decide
  have hmat : d4WordMatrix [3, 2, 1, 3, 2, 1, 0, 1, 3, 2, 1, 0] = -1 := by
    rw [← coe_d4WeylToMatrixHom_wordProd, ← d4Class12_eq_level12_word,
      d4Class12_matrix_eq_neg_one]
  refine ⟨hw, hwt, ?_⟩
  rw [map_matr_d4SnowDoubleLevels_eq 12, hw, List.map_cons, List.map_nil, hmat]

/-- Agreement in `d4RootDatum.weylGroup` between the unique level-$12$ word of
`d4SnowDoubleLevels 12` and `d4Class12Word`. -/
theorem d4Level12Word_eq_d4Class12Word :
    d4WordProd [3, 2, 1, 3, 2, 1, 0, 1, 3, 2, 1, 0] = d4WordProd d4Class12Word :=
  d4Class12_eq_level12_word.symm

/-! ### Section 5: Singular Dominant Weight Maximal-Level Sharpness on $D_4$ -/

/-- The first fundamental dominant weight `ϖ₁` of `d4RationalRootSystem` (`![1, 0, 0, 0]`). -/
noncomputable def d4FirstFundWeightRat : Fin (TauCeti.DynkinType.D 4).rank → ℚ :=
  d4RationalBase.fundamentalWeightBasis (d4RationalSupportEquiv 0)

/-- Definitional unfolding of `d4FirstFundWeightRat`. -/
lemma d4FirstFundWeightRat_def :
    d4FirstFundWeightRat = d4RationalBase.fundamentalWeightBasis (d4RationalSupportEquiv 0) :=
  (rfl)

/-- Fundamental-weight coordinates of `d4FirstFundWeightRat`: `![1, 0, 0, 0]`. -/
@[simp]
theorem baseCoords_d4FirstFundWeightRat :
    baseCoords d4RationalRootSystem d4RationalBase d4RationalSupportEquiv d4FirstFundWeightRat =
      ![1, 0, 0, 0] := by
  ext j
  rw [baseCoords_apply, weightCoords_apply, d4FirstFundWeightRat_def,
    coroot'_fundamentalWeightBasis]
  have hinj : d4RationalSupportEquiv 0 = d4RationalSupportEquiv j ↔ (0 : Fin 4) = j :=
    d4RationalSupportEquiv.injective.eq_iff
  simp only [hinj]
  fin_cases j <;> simp

/-- `reindexedCoords` of `d4FirstFundWeightRat` equals `![1, 0, 0, 0]`. -/
@[simp]
theorem reindexedCoords_d4FirstFundWeightRat :
    reindexedCoords d4RationalRootSystem d4RationalBase d4RationalSupportEquiv
      d4FirstFundWeightRat = ![1, 0, 0, 0] := by
  ext j
  change weightCoords d4RationalRootSystem d4RationalBase d4FirstFundWeightRat
      (d4RationalSupportEquiv j) = ![1, 0, 0, 0] j
  rw [← baseCoords_apply, baseCoords_d4FirstFundWeightRat]

/-- `d4FirstFundWeightRat` belongs to `dominantWeightSet d4RationalRootSystem d4RationalBase`. -/
theorem d4FirstFundWeightRat_mem_dominantWeightSet :
    d4FirstFundWeightRat ∈ dominantWeightSet d4RationalRootSystem d4RationalBase := by
  rw [mem_dominantWeightSet_iff_isDominantIntegral, d4RationalBase.isDominantIntegral_iff]
  intro k hk
  obtain ⟨j, hj⟩ := d4RationalSupportEquiv.surjective ⟨k, hk⟩
  have hcor : d4RationalRootSystem.coroot' k d4FirstFundWeightRat =
      baseCoords d4RationalRootSystem d4RationalBase d4RationalSupportEquiv
        d4FirstFundWeightRat j := by
    rw [baseCoords_apply, weightCoords_apply, hj]
  rw [hcor, baseCoords_d4FirstFundWeightRat]
  fin_cases j
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩

/-- `d4FirstFundWeightRat` is a nonzero dominant weight. -/
theorem d4FirstFundWeightRat_ne_zero : d4FirstFundWeightRat ≠ 0 := by
  intro h0
  have h := congrFun (congrArg
    (baseCoords d4RationalRootSystem d4RationalBase d4RationalSupportEquiv) h0) 0
  rw [baseCoords_d4FirstFundWeightRat] at h
  have hzero : baseCoords d4RationalRootSystem d4RationalBase d4RationalSupportEquiv 0 0 = 0 := by
    rw [baseCoords_d4Rational_apply]; rfl
  rw [hzero] at h
  norm_num at h

private lemma snowLevels_rat_eq_map_intCast (y₀ : Fin 4 → ℤ) (k : ℕ) :
    snowLevels d4CartanMatrix (List.finRange 4) (fun i ↦ (y₀ i : ℚ)) k =
      (snowLevels d4CartanMatrix (List.finRange 4) y₀ k).map (fun y i ↦ (y i : ℚ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change snowNextLevel d4CartanMatrix (List.finRange 4)
        (snowLevels d4CartanMatrix (List.finRange 4) (fun i ↦ (y₀ i : ℚ)) k) =
      (snowNextLevel d4CartanMatrix (List.finRange 4)
        (snowLevels d4CartanMatrix (List.finRange 4) y₀ k)).map (fun y i ↦ (y i : ℚ))
    rw [ih]
    change (((snowLevels d4CartanMatrix (List.finRange 4) y₀ k).map (fun y i ↦ (y i : ℚ))).flatMap
        fun y ↦ ((List.finRange 4).filter
          fun p ↦ snowAcceptsCoord d4CartanMatrix (List.finRange 4) y p).map
            fun p ↦ snowCoordReflect d4CartanMatrix p y) =
      ((snowLevels d4CartanMatrix (List.finRange 4) y₀ k).flatMap fun y ↦
        ((List.finRange 4).filter
          fun p ↦ snowAcceptsCoord d4CartanMatrix (List.finRange 4) y p).map
            fun p ↦ snowCoordReflect d4CartanMatrix p y).map (fun y i ↦ (y i : ℚ))
    rw [List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun y _ ↦ ?_
    have hfilt : (List.finRange 4).filter
        (fun p ↦ snowAcceptsCoord d4CartanMatrix (List.finRange 4) (fun i ↦ (y i : ℚ)) p) =
        (List.finRange 4).filter
          (fun p ↦ snowAcceptsCoord d4CartanMatrix (List.finRange 4) y p) :=
      List.filter_congr fun p _ ↦ snowAcceptsCoord_intCast d4CartanMatrix y p
    rw [hfilt, List.map_map]
    refine List.map_congr_left fun p _ ↦ ?_
    exact snowCoordReflect_intCast d4CartanMatrix p y

private lemma ncard_orbitLevel_d4FirstFundWeightRat_eq_length (k : ℕ) :
    (orbitLevel d4RationalRootSystem d4RationalBase d4FirstFundWeightRat k).ncard =
      (snowLevels d4CartanMatrix (List.finRange 4) (![1, 0, 0, 0] : Fin 4 → ℤ) k).length := by
  classical
  have hdom : d4FirstFundWeightRat ∈
      RootPairing.dominantChamber d4RationalRootSystem d4RationalBase :=
    ((mem_dominantWeightSet d4RationalRootSystem d4RationalBase).mp
      d4FirstFundWeightRat_mem_dominantWeightSet).2
  obtain ⟨hnodup, hmem⟩ := nodup_and_mem_snowLevels_iff d4RationalRootSystem d4RationalBase
    d4RationalSupportEquiv (List.nodup_finRange 4) List.mem_finRange hdom k
  rw [reindexedCartan_d4Rational, reindexedCoords_d4FirstFundWeightRat] at hnodup hmem
  have hcast : (![1, 0, 0, 0] : Fin 4 → ℚ) = fun i ↦ ((![1, 0, 0, 0] : Fin 4 → ℤ) i : ℚ) := by
    ext i; fin_cases i <;> simp
  set L_Q := snowLevels d4CartanMatrix (List.finRange 4) (![1, 0, 0, 0] : Fin 4 → ℚ) k
  set coords := reindexedCoords d4RationalRootSystem d4RationalBase d4RationalSupportEquiv
  have hinj : Injective coords :=
    reindexedCoords_injective d4RationalRootSystem d4RationalBase d4RationalSupportEquiv
  have himg : coords '' orbitLevel d4RationalRootSystem d4RationalBase d4FirstFundWeightRat k =
      (L_Q.toFinset : Set (Fin 4 → ℚ)) := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset]
    exact ⟨fun ⟨ξ, hξ, hy⟩ ↦ (hmem y).mpr ⟨ξ, hξ, hy⟩, fun hy ↦ (hmem y).mp hy⟩
  rw [← Set.ncard_image_of_injective _ hinj, himg, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hnodup]
  change L_Q.length = _
  rw [show L_Q = snowLevels d4CartanMatrix (List.finRange 4)
      (fun i ↦ ((![1, 0, 0, 0] : Fin 4 → ℤ) i : ℚ)) k by rw [← hcast],
    snowLevels_rat_eq_map_intCast, List.length_map]

/-- Across levels `k = 0..6`, the Weyl orbit `W(D_4) · ϖ₁` of the singular dominant weight
`d4FirstFundWeightRat` has level sizes `[1, 1, 1, 2, 1, 1, 1]`. -/
theorem map_ncard_orbitLevel_d4FirstFundWeightRat :
    (List.range 7).map
      (fun k ↦ (orbitLevel d4RationalRootSystem d4RationalBase d4FirstFundWeightRat k).ncard) =
      [1, 1, 1, 2, 1, 1, 1] := by
  have hcongr : (List.range 7).map
      (fun k ↦ (orbitLevel d4RationalRootSystem d4RationalBase d4FirstFundWeightRat k).ncard) =
      (List.range 7).map (fun k ↦
        (snowLevels d4CartanMatrix (List.finRange 4) (![1, 0, 0, 0] : Fin 4 → ℤ) k).length) :=
    List.map_congr_left fun k _ ↦ ncard_orbitLevel_d4FirstFundWeightRat_eq_length k
  rw [hcongr]
  decide

/-- Level `6` of `W(D_4) · ϖ₁` is nonempty (`ncard = 1`), achieved at `-ϖ₁`. -/
theorem orbitLevel_d4FirstFundWeightRat_six_nonempty :
    (orbitLevel d4RationalRootSystem d4RationalBase d4FirstFundWeightRat 6).Nonempty := by
  apply Set.nonempty_of_ncard_ne_zero
  rw [ncard_orbitLevel_d4FirstFundWeightRat_eq_length 6]
  decide

/-- **Singular dominant weight maximal-level sharpness**: for every `k ≥ 7`, level `k` of
`W(D_4) · ϖ₁` is empty, so the maximal inhabited level of `ϖ₁ ∈ Λ⁺ \ {0}` is `6 < 12 = |Φ⁺|`. -/
theorem orbitLevel_d4FirstFundWeightRat_eq_empty_of_ge_seven {k : ℕ} (hk : 7 ≤ k) :
    orbitLevel d4RationalRootSystem d4RationalBase d4FirstFundWeightRat k = ∅ := by
  have hdom : d4FirstFundWeightRat ∈
      RootPairing.dominantChamber d4RationalRootSystem d4RationalBase :=
    ((mem_dominantWeightSet d4RationalRootSystem d4RationalBase).mp
      d4FirstFundWeightRat_mem_dominantWeightSet).2
  have h7 : orbitLevel d4RationalRootSystem d4RationalBase d4FirstFundWeightRat 7 = ∅ := by
    apply (Set.ncard_eq_zero (s := orbitLevel d4RationalRootSystem d4RationalBase
      d4FirstFundWeightRat 7) (finite_orbitLevel _ _ _ 7)).mp
    rw [ncard_orbitLevel_d4FirstFundWeightRat_eq_length 7]
    decide
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => exact h7
  | succ m ih =>
    have hm : 7 + (m + 1) = (7 + m) + 1 := by omega
    rw [hm, orbitLevel_succ_eq d4RationalRootSystem d4RationalBase hdom (7 + m), ih (by omega)]
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, hξ, _⟩ ↦ hξ

/-- At `k = |Φ⁺| = 12`, `orbitLevel d4RationalRootSystem d4RationalBase d4FirstFundWeightRat 12` is
empty, contrasting with `orbitLevel_ncard_posRoots_of_mem_openDominantChamber` for regular dominant
weights. -/
theorem orbitLevel_d4FirstFundWeightRat_ncard_posRoots_eq_empty :
    orbitLevel d4RationalRootSystem d4RationalBase d4FirstFundWeightRat
      (TauCeti.posRoots d4RationalRootSystem d4RationalBase).ncard = ∅ := by
  rw [ncard_posRoots_d4Rational]
  exact orbitLevel_d4FirstFundWeightRat_eq_empty_of_ge_seven (by decide)

/-- The Weyl orbit `W(D_4) · ϖ₁` has total cardinality `8` (`1 + 1 + 1 + 2 + 1 + 1 + 1 = 8 < 192`).
-/
theorem ncard_orbit_d4FirstFundWeightRat :
    (MulAction.orbit d4RationalRootSystem.weylGroup d4FirstFundWeightRat).ncard = 8 := by
  classical
  rw [← iUnion_orbitLevel_eq_orbit d4RationalRootSystem d4RationalBase d4FirstFundWeightRat,
    ncard_posRoots_d4Rational]
  have hunion :
      (⋃ k ≤ 12, orbitLevel d4RationalRootSystem d4RationalBase d4FirstFundWeightRat k) =
        ↑((Finset.range 13).biUnion fun k ↦
          orbitLevelFinset d4RationalRootSystem d4RationalBase d4FirstFundWeightRat k) := by
    ext ξ
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range,
      mem_orbitLevelFinset]
    exact ⟨fun ⟨k, hk, hξ⟩ ↦ ⟨k, by omega, hξ⟩, fun ⟨k, hk, hξ⟩ ↦ ⟨k, by omega, hξ⟩⟩
  have hpwd : ((Finset.range 13 : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k ↦ orbitLevelFinset d4RationalRootSystem d4RationalBase d4FirstFundWeightRat k) := by
    intro k _ l _ hne
    dsimp only [Function.onFun]
    rw [← Finset.disjoint_coe, coe_orbitLevelFinset, coe_orbitLevelFinset]
    exact pairwiseDisjoint_orbitLevel d4RationalRootSystem d4RationalBase d4FirstFundWeightRat hne
  rw [hunion, Set.ncard_coe_finset, Finset.card_biUnion hpwd]
  have hcard_eq : ∀ k : ℕ,
      (orbitLevelFinset d4RationalRootSystem d4RationalBase d4FirstFundWeightRat k).card =
        (snowLevels d4CartanMatrix (List.finRange 4) (![1, 0, 0, 0] : Fin 4 → ℤ) k).length := by
    intro k
    rw [← Set.ncard_coe_finset, coe_orbitLevelFinset]
    exact ncard_orbitLevel_d4FirstFundWeightRat_eq_length k
  simp_rw [hcard_eq]
  decide

end Papers.arxiv_2212_03156
