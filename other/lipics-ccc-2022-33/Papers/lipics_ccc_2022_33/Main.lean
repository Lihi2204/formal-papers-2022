/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Further Collapses in TFNP",
   lipics-ccc-2022-33, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.33. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_33.Defs
public import Papers.lipics_ccc_2022_33.SinkOfLine
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Completeness
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.PotentialLineNormalization
import Papers.lipics_ccc_2022_33.GridBasics
import Papers.lipics_ccc_2022_33.GridCompleteness
import Papers.lipics_ccc_2022_33.PHPCompleteness
import Papers.lipics_ccc_2022_33.PathPigeonholeSec6
import Papers.lipics_ccc_2022_33.SOPLCollapse
import Papers.lipics_ccc_2022_33.EOPLCollapse

/-!
# Main Collapse Theorems of *Further Collapses in TFNP*

This module assembles the headline results of Göös, Hollender, Jain, Maystre, Pires, Robere,
and Tao (CCC 2022, DOI `10.4230/LIPIcs.CCC.2022.33`):

## Main results

* `Papers.«lipics-ccc-2022-33».theorem_2_sopl_eq_pls_inter_ppads` (Theorem 2):
  `SOPL = PLS ∩ PPADS`.
* `Papers.«lipics-ccc-2022-33».pls_inter_ppad_eq_sopl_inter_ppad` (Section 5):
  `PLS ∩ PPAD = SOPL ∩ PPAD`.
* `Papers.«lipics-ccc-2022-33».theorem_1_eopl_eq_pls_inter_ppad` (Theorem 1):
  `EOPL = PLS ∩ PPAD`.
* `Papers.«lipics-ccc-2022-33».eq_2_sod_meet_endOfLine_reducible_eoPL` (Equation (2)):
  `SoD ⋏ EoL ≤ EoPL`.
* `Papers.«lipics-ccc-2022-33».eq_3_sod_meet_soL_reducible_soPL` (Equation (3)):
  `SoD ⋏ SoL ≤ SoPL`.
* `Papers.«lipics-ccc-2022-33».PathInjPHP_searchComplete` & `PathBijPHP_searchHard` (Section 6):
  `Path-INJ-PHP_f` is `PPADS`-complete and `Path-BIJ-PHP_f` is `PPAD`-hard.
-/

public section

namespace Papers.lipics_ccc_2022_33

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Theorem 2: `SOPL = PLS ∩ PPADS` -/

/-- **Theorem 2** (Göös et al., CCC 2022): `SOPL = PLS ∩ PPADS`. -/
theorem theorem_2_sopl_eq_pls_inter_ppads {α : Type} {enc : α ↪ List Bool} :
    SOPL enc = PLS enc ∩ PPADS enc := by
  apply Set.Subset.antisymm
  · exact Set.subset_inter SOPL_subset_PLS SOPL_subset_PPADS
  · exact subset_of_searchMeet_reducible SoD_searchComplete InjPHP_searchComplete
      isTotalSearch_SoD lemma_7_sod_meet_injPHP_reducible_soPL SoPL_mem_SOPL
      (fun h => (mem_PLS.mp h).1) (fun hred hR hT => hred.mem_SOPL hR hT)

/-! ### Section 5 & Theorem 1: `EOPL = PLS ∩ PPAD` -/

/-- Section 5 consequence of Theorem 2 and `PPAD ⊆ PPADS`:
`PLS ∩ PPAD = SOPL ∩ PPAD`. -/
theorem pls_inter_ppad_eq_sopl_inter_ppad {α : Type} {enc : α ↪ List Bool} :
    PLS enc ∩ PPAD enc = SOPL enc ∩ PPAD enc := by
  rw [theorem_2_sopl_eq_pls_inter_ppads]
  ext R
  exact ⟨fun ⟨hPLS, hPPAD⟩ => ⟨⟨hPLS, PPAD_subset_PPADS hPPAD⟩, hPPAD⟩,
    fun ⟨⟨hPLS, _⟩, hPPAD⟩ => ⟨hPLS, hPPAD⟩⟩

/-- **Theorem 1** (Göös et al., CCC 2022): `EOPL = PLS ∩ PPAD`. -/
theorem theorem_1_eopl_eq_pls_inter_ppad {α : Type} {enc : α ↪ List Bool} :
    EOPL enc = PLS enc ∩ PPAD enc := by
  apply Set.Subset.antisymm
  · exact Set.subset_inter EOPL_subset_PLS EOPL_subset_PPAD
  · rw [pls_inter_ppad_eq_sopl_inter_ppad]
    exact subset_of_searchMeet_reducible SoPL_searchComplete BijPHP_searchComplete
      isTotalSearch_SoPL lemma_8_sopl_meet_bijPHP_reducible_eoPL EoPL_mem_EOPL
      (fun h => (mem_SOPL.mp h).1) (fun hred hR hT => hred.mem_EOPL hR hT)

/-! ### Equations (2) and (3): Meet Reductions -/

/-- **Equation (3)** (Göös et al., CCC 2022): `SoD ⋏ SoL ≤ SoPL`. -/
theorem eq_3_sod_meet_soL_reducible_soPL :
    SearchReducible (encPair encSoD encEndOfLine) encSoPL (searchMeet SoD SinkOfLine) SoPL := by
  have hFNP : searchMeet SoD SinkOfLine ∈ FNP (encPair encSoD encEndOfLine) :=
    searchMeet_mem_FNP SoD_mem_FNP (mem_PPADS.mp SinkOfLine_mem_PPADS).1
  have hPLS : searchMeet SoD SinkOfLine ∈ PLS (encPair encSoD encEndOfLine) :=
    (searchMeet_searchReducible_left isTotalSearch_SoD).mem_PLS hFNP SoD_mem_PLS
  have hPPADS : searchMeet SoD SinkOfLine ∈ PPADS (encPair encSoD encEndOfLine) :=
    (searchMeet_searchReducible_right isTotalSearch_SinkOfLine).mem_PPADS hFNP SinkOfLine_mem_PPADS
  have hSOPL : searchMeet SoD SinkOfLine ∈ SOPL (encPair encSoD encEndOfLine) := by
    rw [theorem_2_sopl_eq_pls_inter_ppads]
    exact ⟨hPLS, hPPADS⟩
  exact SoPL_searchComplete.2 _ _ hSOPL

/-- **Equation (2)** (Göös et al., CCC 2022): `SoD ⋏ EoL ≤ EoPL`. -/
theorem eq_2_sod_meet_endOfLine_reducible_eoPL :
    SearchReducible (encPair encSoD encEndOfLine) encEoPL (searchMeet SoD EndOfLine) EoPL := by
  have hEoL_PPAD : EndOfLine ∈ PPAD encEndOfLine := EndOfLine_searchComplete.1
  have hFNP : searchMeet SoD EndOfLine ∈ FNP (encPair encSoD encEndOfLine) :=
    searchMeet_mem_FNP SoD_mem_FNP (mem_PPAD.mp hEoL_PPAD).1
  have hPLS : searchMeet SoD EndOfLine ∈ PLS (encPair encSoD encEndOfLine) :=
    (searchMeet_searchReducible_left isTotalSearch_SoD).mem_PLS hFNP SoD_mem_PLS
  have hPPAD : searchMeet SoD EndOfLine ∈ PPAD (encPair encSoD encEndOfLine) :=
    (searchMeet_searchReducible_right isTotalSearch_EndOfLine).mem_PPAD hFNP hEoL_PPAD
  have hEOPL : searchMeet SoD EndOfLine ∈ EOPL (encPair encSoD encEndOfLine) := by
    rw [theorem_1_eopl_eq_pls_inter_ppad]
    exact ⟨hPLS, hPPAD⟩
  exact EoPL_searchComplete.2 _ _ hEOPL

/-! ### Section 6: Path-Pigeonhole Completeness and Hardness -/

/-- **Section 6**: For any polytime `f` with `∀ t, t < f t`, `Path-INJ-PHP_f` is
`PPADS`-complete. -/
theorem PathInjPHP_searchComplete {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encNat encNat) (hgt : ∀ t, t < f t) :
    SearchComplete @PPADS (encPathInjPHP f) (PathInjPHP f) :=
  pathInjPHP_searchComplete_of_injPHP hf hgt InjPHP_searchComplete

/-- **Section 6**: For any polytime `f` with `∀ t, t < f t`, `Path-BIJ-PHP_f` is
`PPAD`-hard. -/
theorem PathBijPHP_searchHard {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encNat encNat) (hgt : ∀ t, t < f t) :
    SearchHard @PPAD (encPathBijPHP f) (PathBijPHP f) :=
  pathBijPHP_searchHard_of_bijPHP hf hgt BijPHP_searchComplete.2

end Papers.lipics_ccc_2022_33
