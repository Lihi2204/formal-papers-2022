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

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Datum
public import Papers.arxiv_2212_03156.D4ConjugacyClasses
public import Papers.arxiv_2212_03156.D4SnowLevels

import all Papers.arxiv_2212_03156.SnowAlgorithm
import all Papers.arxiv_2212_03156.TypeD4RootSystem
import all Papers.arxiv_2212_03156.D4ConjugacyClasses
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.Index
import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Lattice
import TauCeti.LinearAlgebra.RootSystem.Weyl.Automorphism

/-!
# Order of $W(E_7)$ and Cross-Table Lookup Between $W(D_4)$ Conjugacy Classes and Snow Levels

This module completes two cross-cutting concrete verifications from `arXiv:2212.03156v1`, proved
under standard Lean axioms:

1. **Order of the finite Weyl group $W(E_7)$**: proves
   `Nat.card TauCeti.DynkinType.e7SimplyConnectedRootDatum.weylGroup = 2903040` via the
   Bourbaki simple-root stabilizer chain (`126 · 60 · 16 · 4 · 3 · 2 · 1 = 2903040`), completing the
   four benchmark Weyl group orders (`B_7`, `E_7`, `D_8`, `B_8`) displayed in §1.2 and Table 2.1.
2. **Cross-table `(Level, N^o in Level)` lookup from §6 into §5 (`d4SnowDoubleLevels`)**: proves
   that every reduced word `ω ∈ d4ConjClassTableWords c` across all $13$ conjugacy classes of
   $W(D_4)$ is literally a Snow-canonical reduced word in `d4SnowDoubleLevels ω.length` and
   verifies the `(Level, N^o in Level)` lookup coordinates across all $192$ entries of §6,
   accounting for the `1`-based indexing in `D4_CCLLatex_0_1.tex` (classes `0` and `1`) versus the
   `0`-based indexing in `D4_CCLLatex_2.tex`–`D4_CCLLatex_11_12.tex` (classes `2` through `12`).

## Main declarations

- `Papers.arxiv_2212_03156.natCard_e7WeylGroup`: exact cardinality $|W(E_7)| = 2903040$ on the
  canonical simply connected $E_7$ root datum.
- `Papers.arxiv_2212_03156.mem_map_word_d4SnowDoubleLevels_of_mem_tableWords`: every word in
  `d4ConjClassTableWords c` appears in `(d4SnowDoubleLevels ω.length).map SnowDoubleElem.word`.
- `Papers.arxiv_2212_03156.d4ConjClassTableLocations`,
  `Papers.arxiv_2212_03156.d4ConjClassTableEntries`,
  `Papers.arxiv_2212_03156.d4NormalizedLevelIndex`: printed `(Level, N^o in Level)` coordinates
  for all $192$ conjugacy-class table entries and normalized `0`-based level index.
- `Papers.arxiv_2212_03156.level_eq_length_of_mem_d4ConjClassTableEntries`,
  `Papers.arxiv_2212_03156.d4ConjClassTableEntries_zeroBased_lookup_of_two_le`,
  `Papers.arxiv_2212_03156.d4ConjClassTableEntries_oneBased_lookup_of_lt_two`,
  `Papers.arxiv_2212_03156.d4ConjClassTableEntries_normalized_lookup`,
  `Papers.arxiv_2212_03156.nodup_d4AllConjClassNormalizedLocations`,
  `Papers.arxiv_2212_03156.mem_d4AllConjClassNormalizedLocations_iff`: exact cross-table lookup
  into `d4SnowDoubleLevels` and duplicate-free bijection onto all $192$ `(lvl, idx)` slots.
- `Papers.arxiv_2212_03156.d4ConjClass0_printedIdx_out_of_bounds`,
  `Papers.arxiv_2212_03156.d4ConjClass1_printedIdx_out_of_bounds`,
  `Papers.arxiv_2212_03156.d4ConjClass1_class6_level3_idx6_collision`: counterexamples showing
  that `D4_CCLLatex_0_1.tex` prints `1`-based `N^o in Level` indices (`idx + 1`) rather than the
  `0`-based `N^o` indices used in §5 and in `D4_CCLLatex_2.tex`–`D4_CCLLatex_11_12.tex`.

## Source correspondence

- §1.2 (`Intro.tex`, lines 99–111) and §2.4, Table 2.1 (, `Intro.tex`,
  line 289): `natCard_e7WeylGroup`.
- §6 (, Tables –,
  `D4_CCLLatex_0_1.tex`–`D4_CCLLatex_11_12.tex`) and §5:
  `mem_map_word_d4SnowDoubleLevels_of_mem_tableWords`, `d4ConjClassTableLocations`,
  `d4ConjClassTableEntries`, `level_eq_length_of_mem_d4ConjClassTableEntries`,
  `d4ConjClassTableEntries_zeroBased_lookup_of_two_le`,
  `d4ConjClassTableEntries_oneBased_lookup_of_lt_two`,
  `d4ConjClassTableEntries_normalized_lookup`,
  `nodup_d4AllConjClassNormalizedLocations`, `mem_d4AllConjClassNormalizedLocations_iff`.

## Formalization Notes

- §6 (`D4_CCLLatex_0_1.tex` vs. `D4_CCLLatex_2.tex`–`D4_CCLLatex_11_12.tex` and §5): all level
  tables in §5 and all conjugacy-class tables for classes `2`–`12` number elements within each
  level `0`-based (`0 .. |L_k| - 1`), whereas `D4_CCLLatex_0_1.tex` (classes `0` and `1`) numbers
  the `N^o in Level` column `1`-based (`idx + 1`), producing out-of-bounds `0`-based indices such
  as `(0, 1)` in $L_0$, `(1, 4)` in $L_1$, and `(3, 16)` in $L_3$, as well as a literal `(3, 6)`
  label collision between $s_2 s_1 s_2$ (class `1`, `0`-based index `5`) and $s_3 s_1 s_2$
  (class `6`, `0`-based index `6`).
-/

public section

namespace Papers.arxiv_2212_03156

open Function MulAction Set

/-! ### Section 1: Exact Order of the Finite Weyl Group $W(E_7)$ -/

section E7WeylOrder

open TauCeti.DynkinType

private theorem e7Root_dotProduct_e7Coroot_e7SimpleIndex (j : Fin 126) (i : Fin 7) :
    e7Root j ⬝ᵥ e7Coroot (e7SimpleIndex i) = e7Root j i := by
  rw [coroot_e7SimpleIndex, dotProduct_single, mul_one]

private theorem exists_weylGroup_smul_eq_of_dotProduct_eq_one {i j : Fin 126}
    (h : e7Root i ⬝ᵥ e7Coroot j = 1) :
    ∃ g : e7SimplyConnectedRootDatum.weylGroup, g • j = i ∧
      ∀ m : Fin 126, e7Root m ⬝ᵥ e7Coroot i = e7Root m ⬝ᵥ e7Coroot j → g • m = m := by
  have h' : e7Root j ⬝ᵥ e7Coroot i = 1 := by rw [e7Root_dotProduct_e7Coroot_comm, h]
  obtain ⟨r, hr⟩ := exists_e7Coroot_eq (v := e7Coroot i - e7Coroot j) (by
    rw [Matrix.sub_vecMul, ← e7Root_apply, ← e7Root_apply, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, e7Root_dotProduct_coroot, e7Root_dotProduct_coroot, h, h']
    norm_num)
  have hroot : e7Root r = e7Root i - e7Root j := by
    rw [e7Root_apply, hr, Matrix.sub_vecMul, ← e7Root_apply, ← e7Root_apply]
  have hpair (m : Fin 126) : e7SimplyConnectedRootDatum.pairing m r =
      e7Root m ⬝ᵥ e7Coroot i - e7Root m ⬝ᵥ e7Coroot j := by
    rw [e7SimplyConnectedRootDatum_pairing, hr, dotProduct_sub]
  let g : e7SimplyConnectedRootDatum.weylGroup :=
    RootPairing.weylGroup.ofIdx e7SimplyConnectedRootDatum r
  have hsmul (m : Fin 126) : g • m = e7SimplyConnectedRootDatum.reflectionPerm r m := by
    change (RootPairing.Equiv.reflection e7SimplyConnectedRootDatum r :
      e7SimplyConnectedRootDatum.Aut) • m = _
    rw [RootPairing.Equiv.smul_index_eq_indexEquiv,
      RootPairing.Equiv.reflection_indexEquiv e7SimplyConnectedRootDatum r]
  refine ⟨g, ?_, fun m hm ↦ ?_⟩
  · rw [hsmul]
    apply e7Root.injective
    rw [← e7SimplyConnectedRootDatum_root, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_root, hpair, h', e7Root_dotProduct_coroot,
      e7SimplyConnectedRootDatum_root, hroot]
    abel
  · rw [hsmul]
    exact e7SimplyConnectedRootDatum.reflectionPerm_eq_of_pairing_eq_zero
      (by rw [hpair, hm, sub_self])

private def e7CorootFast (j : Fin 126) : Fin 7 → ℤ :=
  if hj : (j : ℕ) < 63 then e7PositiveCoroot ⟨j, hj⟩
  else -e7PositiveCoroot ⟨((j : ℕ) - 63) % 63, Nat.mod_lt _ (by decide)⟩

private lemma e7CorootFast_eq (j : Fin 126) : e7CorootFast j = e7Coroot j := by
  rw [e7Coroot_apply, e7CorootFast]
  split_ifs with hj
  · rfl
  · congr 2
    ext
    dsimp only
    exact Nat.mod_eq_of_lt (by omega)

private def e7CartanFast (r s : Fin 7) : ℤ :=
  match (r : ℕ), (s : ℕ) with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => 2
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 | 2, 3 | 3, 2 | 3, 4 | 4, 3 | 4, 5 | 5, 4 | 5, 6 | 6, 5 => -1
  | _, _ => 0

private lemma e7CartanFast_eq (r s : Fin 7) : e7CartanFast r s = CartanMatrix.E 7 r s := by
  rw [CartanMatrix.E_seven_eq]
  fin_cases r <;> fin_cases s <;> decide

private def e7RootFast (j : Fin 126) (s : Fin 7) : ℤ :=
  let c := e7CorootFast j
  c 0 * e7CartanFast 0 s + c 1 * e7CartanFast 1 s + c 2 * e7CartanFast 2 s +
    c 3 * e7CartanFast 3 s + c 4 * e7CartanFast 4 s + c 5 * e7CartanFast 5 s +
    c 6 * e7CartanFast 6 s

private lemma e7RootFast_eq (j : Fin 126) (s : Fin 7) : e7RootFast j s = e7Root j s := by
  rw [e7Root_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_seven]
  simp only [e7RootFast, e7CorootFast_eq, e7CartanFast_eq]

private def e7DotFast (j l : Fin 126) : ℤ :=
  let r := e7RootFast j
  let c := e7CorootFast l
  r 0 * c 0 + r 1 * c 1 + r 2 * c 2 + r 3 * c 3 + r 4 * c 4 + r 5 * c 5 + r 6 * c 6

private lemma e7DotFast_eq (j l : Fin 126) : e7DotFast j l = e7Root j ⬝ᵥ e7Coroot l := by
  rw [dotProduct, Fin.sum_univ_seven]
  simp only [e7DotFast, e7RootFast_eq, e7CorootFast_eq]

private def e7StepWitness (k : Fin 7) (j : Fin 126) : Fin 126 :=
  match (k : ℕ) with
  | 0 =>
    match (j : ℕ) with
    | 17 | 22 | 27 | 31 | 81 | 86 | 92 | 96 => 1
    | 63 => 2
    | 10 | 28 | 32 | 36 | 75 | 93 | 97 | 101 => 3
    | 15 | 37 | 41 | 87 | 102 | 105 => 4
    | 20 | 45 | 98 | 109 => 5
    | 25 | 106 => 6
    | 2 | 40 | 44 | 47 | 48 | 50 | 52 | 66 | 72 | 74 | 77 | 79 | 82 | 84 | 89 | 123 => 12
    | 3 | 51 | 53 | 55 | 64 | 67 | 71 | 76 | 122 => 18
    | 4 | 9 | 57 | 68 | 70 | 121 => 23
    | 1 | 11 | 54 | 56 | 58 | 120 => 24
    | 5 | 8 | 14 | 69 | 119 => 29
    | 16 | 59 | 118 => 30
    | 6 | 7 | 13 | 19 | 117 => 33
    | 21 | 116 => 34
    | 60 | 115 => 35
    | 26 | 114 => 38
    | 113 => 39
    | 61 | 112 => 40
    | 111 => 42
    | 110 => 43
    | 107 => 46
    | 103 => 49
    | 125 => 103
    | _ => 0
  | 1 =>
    match (j : ℕ) with
    | 11 | 16 | 21 | 26 | 54 | 56 | 58 | 59 | 66 | 72 | 77 | 82 | 114 | 116 | 118 | 120 => 1
    | 64 => 3
    | 9 | 57 | 74 | 121 => 4
    | 14 | 55 | 79 | 119 => 5
    | 19 | 53 | 84 | 117 => 6
    | 3 | 60 | 67 | 71 | 76 | 111 | 113 | 115 => 11
    | 4 | 68 | 70 | 107 | 110 => 16
    | 5 | 8 | 69 | 103 => 21
    | 6 | 7 | 13 => 26
    | 51 | 89 => 40
    | 40 | 44 | 48 => 54
    | 47 | 50 => 56
    | 52 => 58
    | 123 => 66
    | 122 => 67
    | _ => 0
  | 2 =>
    match (j : ℕ) with
    | 61 | 98 | 102 | 105 | 106 | 109 | 112 => 2
    | 75 => 28
    | 28 | 32 | 36 | 37 | 41 | 45 => 61
    | 125 => 98
    | _ => 0
  | 3 =>
    match (j : ℕ) with
    | 9 | 14 | 19 => 3
    | _ => 0
  | 4 =>
    match (j : ℕ) with
    | 8 | 13 => 4
    | _ => 0
  | 5 =>
    match (j : ℕ) with
    | 7 => 5
    | _ => 0
  | _ => 0

private def e7MatchesPrefixBool (k : Fin 7) (j : Fin 126) : Bool :=
  (List.finRange 7).all fun i ↦ !(decide (i < k)) || decide (e7RootFast j i = e7CartanFast k i)

private lemma e7MatchesPrefixBool_iff (k : Fin 7) (j : Fin 126) :
    e7MatchesPrefixBool k j = true ↔ ∀ i : Fin 7, i < k → e7Root j i = CartanMatrix.E 7 k i := by
  simp only [e7MatchesPrefixBool, List.all_eq_true, List.mem_finRange, Bool.not_eq_true',
    Bool.or_eq_true, decide_eq_false_iff_not, decide_eq_true_eq, not_lt, true_implies]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · rw [← e7RootFast_eq, ← e7CartanFast_eq]
    exact (h i).resolve_left (not_le.mpr hi)
  · by_cases hi : i < k
    · right
      rw [e7RootFast_eq, e7CartanFast_eq]
      exact h i hi
    · exact Or.inl (not_lt.mp hi)

private def e7Idx126 (s : Fin 14) (r : Fin 9) : Fin 126 :=
  ⟨(9 * s.val + r.val) % 126, Nat.mod_lt _ (by decide)⟩

private def e7IdxEquiv : Fin 14 × Fin 9 ≃ Fin 126 where
  toFun p := e7Idx126 p.1 p.2
  invFun j := (⟨j.val / 9, by omega⟩, ⟨j.val % 9, by omega⟩)
  left_inv p := by
    rcases p with ⟨s, r⟩
    ext <;> dsimp only [e7Idx126] <;> omega
  right_inv j := by
    ext
    dsimp only [e7Idx126]
    omega

private theorem eq_e7SimpleIndex_or_exists_dotProduct_eq_one (k : Fin 7) (j : Fin 126)
    (hj : ∀ i : Fin 7, i < k → e7Root j i = CartanMatrix.E 7 k i) :
    j = e7SimpleIndex k ∨ ∃ l : Fin 126,
      (∀ i : Fin 7, i < k → e7Root l i = CartanMatrix.E 7 k i) ∧
        (2 - e7Root l k).toNat < (2 - e7Root j k).toNat ∧ e7Root j ⬝ᵥ e7Coroot l = 1 := by
  have hj_bool : e7MatchesPrefixBool k j = true := (e7MatchesPrefixBool_iff k j).mpr hj
  have hcert : ∀ (k' : Fin 7) (s : Fin 14) (r : Fin 9),
      e7MatchesPrefixBool k' (e7Idx126 s r) = true →
        ((e7Idx126 s r : Fin 126) : ℕ) = (k' : ℕ) ∨
          (e7MatchesPrefixBool k' (e7StepWitness k' (e7Idx126 s r)) = true ∧
            (2 - e7RootFast (e7StepWitness k' (e7Idx126 s r)) k').toNat <
              (2 - e7RootFast (e7Idx126 s r) k').toNat ∧
            e7DotFast (e7Idx126 s r) (e7StepWitness k' (e7Idx126 s r)) = 1) := by
    intro k' s
    fin_cases k' <;> fin_cases s <;> decide
  obtain ⟨⟨s, r⟩, hsr⟩ := e7IdxEquiv.surjective j
  change e7Idx126 s r = j at hsr
  subst hsr
  rcases hcert k s r hj_bool with heq | ⟨hl_bool, hlt, hdot⟩
  · exact Or.inl (Fin.ext (heq.trans (e7SimpleIndex_val k).symm))
  · refine Or.inr ⟨e7StepWitness k (e7Idx126 s r), (e7MatchesPrefixBool_iff k _).mp hl_bool,
      ?_, ?_⟩
    · simpa only [e7RootFast_eq] using hlt
    · simpa only [e7DotFast_eq] using hdot

private def e7OrbitSizes : Fin 7 → ℕ := ![126, 60, 16, 4, 3, 2, 1]

private def e7SubCount (k : Fin 7) (s : Fin 14) : ℕ :=
  ((List.finRange 9).filter fun r ↦ e7MatchesPrefixBool k (e7Idx126 s r)).length

private theorem card_filter_e7Root_eq_cartan (k : Fin 7) :
    (Finset.univ.filter fun j : Fin 126 ↦
      ∀ i : Fin 7, i < k → e7Root j i = CartanMatrix.E 7 k i).card = e7OrbitSizes k := by
  have hcongr : (Finset.univ.filter fun j : Fin 126 ↦
      ∀ i : Fin 7, i < k → e7Root j i = CartanMatrix.E 7 k i) =
      Finset.univ.filter (fun j : Fin 126 ↦ e7MatchesPrefixBool k j = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e7MatchesPrefixBool_iff]
  have h9 (s : Fin 14) :
      (∑ r : Fin 9, if e7MatchesPrefixBool k (e7Idx126 s r) = true then 1 else 0) =
        e7SubCount k s := by
    rw [← Finset.card_filter]
    have hu : (Finset.univ : Finset (Fin 9)) = (List.finRange 9).toFinset := by simp
    rw [hu, ← List.toFinset_filter,
      List.toFinset_card_of_nodup ((List.nodup_finRange 9).filter _)]
    rfl
  rw [hcongr, Finset.card_filter, ← e7IdxEquiv.sum_comp, Fintype.sum_prod_type]
  change (∑ s : Fin 14, ∑ r : Fin 9,
      if e7MatchesPrefixBool k (e7Idx126 s r) = true then 1 else 0) = e7OrbitSizes k
  simp_rw [h9]
  rw [Fin.sum_univ_def]
  fin_cases k <;> decide

private noncomputable abbrev e7FixingSubgroup (k : ℕ) :
    Subgroup e7SimplyConnectedRootDatum.weylGroup :=
  fixingSubgroup e7SimplyConnectedRootDatum.weylGroup {j : Fin 126 | (j : ℕ) < k}

private theorem orbit_e7FixingSubgroup (k : Fin 7) :
    orbit (e7FixingSubgroup k) (e7SimpleIndex k) =
      {j : Fin 126 | ∀ i : Fin 7, i < k → e7Root j i = CartanMatrix.E 7 k i} := by
  have hfix {g : e7SimplyConnectedRootDatum.weylGroup} (hg : g ∈ e7FixingSubgroup k) {i : Fin 7}
      (hi : i < k) : g • e7SimpleIndex i = e7SimpleIndex i :=
    (mem_fixingSubgroup_iff _).mp hg _ (by simpa [e7SimpleIndex_val] using hi)
  refine subset_antisymm ?_ fun j hj ↦ ?_
  · rintro _ ⟨⟨g, hg⟩, rfl⟩ i hi
    have h : e7SimplyConnectedRootDatum.pairing
        ((g : e7SimplyConnectedRootDatum.Aut) • e7SimpleIndex k)
        ((g : e7SimplyConnectedRootDatum.Aut) • e7SimpleIndex i) =
        e7SimplyConnectedRootDatum.pairing (e7SimpleIndex k) (e7SimpleIndex i) := by
      rw [RootPairing.Equiv.smul_index_eq_indexEquiv, RootPairing.Equiv.smul_index_eq_indexEquiv,
        RootPairing.Hom.pairing]
    change e7SimplyConnectedRootDatum.pairing (g • e7SimpleIndex k) (g • e7SimpleIndex i) = _ at h
    rw [hfix hg hi, e7SimplyConnectedRootDatum_pairing, e7SimplyConnectedRootDatum_pairing,
      e7Root_dotProduct_e7Coroot_e7SimpleIndex, e7Root_dotProduct_e7Coroot_e7SimpleIndex,
      root_e7SimpleIndex] at h
    exact h
  · induction hφ : (2 - e7Root j k).toNat using Nat.strong_induction_on generalizing j with
    | _ n ih =>
      obtain rfl | ⟨l, hl, hlt, hjl⟩ := eq_e7SimpleIndex_or_exists_dotProduct_eq_one k j hj
      · exact mem_orbit_self _
      obtain ⟨g, hgl, hg⟩ := exists_weylGroup_smul_eq_of_dotProduct_eq_one hjl
      have hgk : g ∈ e7FixingSubgroup k := (mem_fixingSubgroup_iff _).mpr fun m hm ↦ hg m (by
        have hm' : m = e7SimpleIndex ⟨m, hm.trans k.isLt⟩ :=
          Fin.ext (e7SimpleIndex_val ⟨m, hm.trans k.isLt⟩).symm
        rw [hm', e7Root_dotProduct_e7Coroot_comm, e7Root_dotProduct_e7Coroot_e7SimpleIndex,
          e7Root_dotProduct_e7Coroot_comm, e7Root_dotProduct_e7Coroot_e7SimpleIndex,
          hj _ hm, hl _ hm])
      have h := mem_orbit_of_mem_orbit (⟨g, hgk⟩ : e7FixingSubgroup k) (ih _ (hφ ▸ hlt) l hl rfl)
      rwa [Subgroup.mk_smul, hgl] at h

private theorem card_e7FixingSubgroup (k : ℕ) (hk : k < 7) :
    Nat.card (e7FixingSubgroup k) = e7OrbitSizes ⟨k, hk⟩ * Nat.card (e7FixingSubgroup (k + 1)) := by
  classical
  have h := Subgroup.relIndex_mul_card
    (stabilizer e7SimplyConnectedRootDatum.weylGroup (e7SimpleIndex ⟨k, hk⟩)) (e7FixingSubgroup k)
  have hinf : stabilizer e7SimplyConnectedRootDatum.weylGroup (e7SimpleIndex ⟨k, hk⟩) ⊓
      e7FixingSubgroup k = e7FixingSubgroup (k + 1) := by
    ext g
    simp only [Subgroup.mem_inf, mem_stabilizer_iff, mem_fixingSubgroup_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h₁, h₂⟩ j hj ↦ ?_,
      fun h ↦ ⟨h _ (by simp [e7SimpleIndex_val]), fun j hj ↦ h j (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact h₂ j hj
    · rwa [show j = e7SimpleIndex ⟨k, hk⟩ from Fin.ext (hj.trans (e7SimpleIndex_val ⟨k, hk⟩).symm)]
  rw [Subgroup.relIndex, stabilizer_subgroupOf, index_stabilizer, hinf] at h
  rw [← h, orbit_e7FixingSubgroup ⟨k, hk⟩, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
    card_filter_e7Root_eq_cartan]

private theorem e7FixingSubgroup_seven : e7FixingSubgroup 7 = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ Subtype.ext ?_
  let f : e7SimplyConnectedRootDatum.Aut := g.1
  have hidx_simple (i : Fin 7) : f.indexEquiv (e7SimpleIndex i) = e7SimpleIndex i := by
    rw [← RootPairing.Equiv.smul_index_eq_indexEquiv]
    exact (mem_fixingSubgroup_iff _).mp hg _ (by simp [e7SimpleIndex_val])
  have hcoweight_single (i : Fin 7) : f.coweightMap (Pi.single i 1) = Pi.single i 1 := by
    have hsymm : f.indexEquiv.symm (e7SimpleIndex i) = e7SimpleIndex i :=
      f.indexEquiv.symm_apply_eq.mpr (hidx_simple i).symm
    have hc := RootPairing.Hom.coroot_coweightMap_apply
      e7SimplyConnectedRootDatum e7SimplyConnectedRootDatum (e7SimpleIndex i) f.toHom
    simpa only [e7SimplyConnectedRootDatum_coroot, hsymm, coroot_e7SimpleIndex] using hc
  have hcoweight (y : Fin 7 → ℤ) : f.coweightMap y = y := by
    have hy : y = ∑ i : Fin 7, y i • Pi.single i 1 := by
      ext m
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    simp only [map_sum, map_zsmul, hcoweight_single]
    exact hy.symm
  have hweight (x : Fin 7 → ℤ) : f.weightMap x = x := by
    ext i
    have ht := congr($f.weight_coweight_transpose (Pi.single i 1) x)
    simpa [hcoweight, dotProduct_single] using ht
  have hidx (j : Fin 126) : f.indexEquiv j = j := by
    apply e7Root.injective
    have hr := RootPairing.Hom.root_weightMap_apply
      e7SimplyConnectedRootDatum e7SimplyConnectedRootDatum j f.toHom
    simpa only [e7SimplyConnectedRootDatum_root, hweight] using hr.symm
  exact RootPairing.Equiv.ext (LinearMap.ext hweight) (LinearMap.ext hcoweight) (Equiv.ext hidx)

/-- The Weyl group $W(E_7)$ of the canonical simply connected root datum
`e7SimplyConnectedRootDatum` has order $2903040$. -/
theorem natCard_e7WeylGroup : Nat.card e7SimplyConnectedRootDatum.weylGroup = 2903040 := by
  have h0 : e7FixingSubgroup 0 = ⊤ := by simp [e7FixingSubgroup]
  rw [← Subgroup.card_top, ← h0]
  simp [card_e7FixingSubgroup, e7FixingSubgroup_seven, e7OrbitSizes]

end E7WeylOrder

/-! ### Section 2: Cross-Table Lookup Between $W(D_4)$ Conjugacy Classes and Snow Levels -/

/-- The printed `(Level, N^o in Level)` lookup pairs for all $192$ entries across the $13$
conjugacy-class tables of $W(D_4)$. -/
def d4ConjClassTableLocations : Fin 13 → List (ℕ × ℕ)
  | 0 => [(0, 1)]
  | 1 => [(1, 1), (1, 2), (1, 3), (1, 4), (3, 6), (3, 11), (3, 16), (5, 15), (5, 23), (5, 25),
          (7, 18), (9, 7)]
  | 2 => [(2, 0), (2, 3), (2, 4), (2, 5), (2, 6), (2, 8), (4, 1), (4, 5), (4, 6), (4, 7),
          (4, 12), (4, 13), (4, 15), (4, 17), (4, 18), (4, 19), (4, 21), (4, 22), (6, 3), (6, 13),
          (6, 19), (6, 20), (6, 22), (6, 24), (8, 5), (8, 6), (8, 7), (8, 9), (8, 11), (8, 13),
          (8, 15), (8, 20)]
  | 3 => [(2, 1), (4, 8), (6, 14), (6, 26), (8, 16), (10, 6)]
  | 4 => [(2, 2), (4, 10), (6, 29), (6, 17), (8, 19), (10, 5)]
  | 5 => [(2, 7), (4, 11), (6, 0), (6, 12), (8, 3), (10, 0)]
  | 6 => [(3, 0), (3, 2), (3, 6), (3, 9), (5, 3), (5, 4), (5, 6), (5, 7), (5, 16), (5, 21),
          (5, 25), (5, 26), (7, 4), (7, 7), (7, 11), (7, 12), (7, 13), (7, 18), (7, 19), (7, 24),
          (9, 7), (9, 9), (9, 13), (9, 15)]
  | 7 => [(3, 1), (3, 4), (3, 7), (3, 13), (5, 1), (5, 2), (5, 9), (5, 10), (5, 17), (5, 18),
          (5, 20), (5, 27), (7, 5), (7, 8), (7, 9), (7, 16), (7, 21), (7, 22), (7, 23), (7, 27),
          (9, 8), (9, 10), (9, 11), (9, 12)]
  | 8 => [(3, 3), (5, 8), (7, 0), (7, 14), (7, 26), (9, 2), (9, 4), (9, 14), (11, 0), (11, 1),
          (11, 2), (11, 3)]
  | 9 => [(3, 8), (3, 11), (3, 12), (3, 14), (5, 0), (5, 5), (5, 11), (5, 12), (5, 13), (5, 15),
          (5, 19), (5, 23), (7, 1), (7, 2), (7, 3), (7, 6), (7, 10), (7, 15), (7, 20), (7, 25),
          (9, 0), (9, 1), (9, 3), (9, 5)]
  | 10 => [(4, 0), (4, 2), (4, 3), (4, 4), (4, 9), (4, 14), (4, 16), (4, 20), (6, 4), (6, 6),
           (6, 7), (6, 9), (6, 16), (6, 27), (8, 0), (8, 1), (8, 2), (8, 4), (8, 8), (8, 10),
           (8, 12), (8, 14), (8, 17), (8, 18), (8, 21), (8, 22), (10, 1), (10, 2), (10, 3),
           (10, 4), (10, 7), (10, 8)]
  | 11 => [(6, 1), (6, 2), (6, 5), (6, 8), (6, 10), (6, 11), (6, 15), (6, 18), (6, 21), (6, 23),
           (6, 25), (6, 28)]
  | 12 => [(12, 0)]

/-- Complete `(word, (level, printedIndex))` rows of the $13$ conjugacy-class tables of $W(D_4)$. -/
def d4ConjClassTableEntries (c : Fin 13) : List (List (Fin 4) × ℕ × ℕ) :=
  (d4ConjClassTableWords c).zip (d4ConjClassTableLocations c)

/-- Definitional unfolding of `d4ConjClassTableEntries`. -/
lemma d4ConjClassTableEntries_def (c : Fin 13) :
    d4ConjClassTableEntries c = (d4ConjClassTableWords c).zip (d4ConjClassTableLocations c) := (rfl)

@[simp]
theorem length_d4ConjClassTableLocations (c : Fin 13) :
    (d4ConjClassTableLocations c).length = d4ConjClassSize c := by
  fin_cases c <;> decide

@[simp]
theorem length_d4ConjClassTableEntries (c : Fin 13) :
    (d4ConjClassTableEntries c).length = d4ConjClassSize c := by
  rw [d4ConjClassTableEntries_def, List.length_zip, length_d4ConjClassTableWords,
    length_d4ConjClassTableLocations, min_self]

/-- Projecting the `Element` column of `d4ConjClassTableEntries c` recovers
`d4ConjClassTableWords c` entry-for-entry. -/
@[simp]
theorem map_fst_d4ConjClassTableEntries (c : Fin 13) :
    (d4ConjClassTableEntries c).map Prod.fst = d4ConjClassTableWords c := by
  rw [d4ConjClassTableEntries_def, List.map_fst_zip]
  rw [length_d4ConjClassTableWords, length_d4ConjClassTableLocations]

private def d4SnowWordsFast (k : ℕ) : List (List (Fin 4)) :=
  (snowDoubleLevels d4CartanMatrix (fun _ ↦ ()) (List.finRange 4) (fun _ ↦ (1 : ℤ)) k).map
    SnowDoubleElem.word

private lemma map_word_snowDoubleLevels_eq_unit {κ R Mat : Type*} [LT κ] [DecidableLT κ] [Ring R]
    [LinearOrder R] [One Mat] [Mul Mat] (C : Matrix κ κ ℤ) (reflMat : κ → Mat) (order : List κ)
    (y₀ : κ → R) (k : ℕ) :
    (snowDoubleLevels C reflMat order y₀ k).map (fun e ↦ (e.weight, e.word)) =
      (snowDoubleLevels C (fun _ ↦ ()) order y₀ k).map (fun e ↦ (e.weight, e.word)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have haux : ∀ (L₁ : List (SnowDoubleElem κ R Mat)) (L₂ : List (SnowDoubleElem κ R Unit)),
        L₁.map (fun e ↦ (e.weight, e.word)) = L₂.map (fun e ↦ (e.weight, e.word)) →
        (snowDoubleNextLevel C reflMat order L₁).map (fun e ↦ (e.weight, e.word)) =
          (snowDoubleNextLevel C (fun _ ↦ ()) order L₂).map (fun e ↦ (e.weight, e.word)) := by
      intro L₁
      induction L₁ with
      | nil =>
        intro L₂ h
        cases L₂ with
        | nil => rfl
        | cons _ _ => cases h
      | cons a rest₁ ihL =>
        intro L₂ h
        cases L₂ with
        | nil => cases h
        | cons b rest₂ =>
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨hw, hwd⟩, hrest⟩ := h
          change ((a :: rest₁).flatMap fun elem ↦
              (order.filter fun p ↦ snowAcceptsCoord C order elem.weight p).map fun p ↦
                snowExtendElem C reflMat p elem).map (fun e ↦ (e.weight, e.word)) =
            ((b :: rest₂).flatMap fun elem ↦
              (order.filter fun p ↦ snowAcceptsCoord C order elem.weight p).map fun p ↦
                snowExtendElem C (fun _ ↦ ()) p elem).map (fun e ↦ (e.weight, e.word))
          simp only [List.flatMap_cons, List.map_append, List.map_map]
          congr 1
          · rw [hw]
            refine List.map_congr_left fun p _ ↦ ?_
            change (snowCoordReflect C p a.weight, p :: a.word) =
              (snowCoordReflect C p b.weight, p :: b.word)
            rw [hw, hwd]
          · exact ihL rest₂ hrest
    exact haux _ _ ih

private lemma map_word_d4SnowDoubleLevels_eq_fast (k : ℕ) :
    (d4SnowDoubleLevels k).map SnowDoubleElem.word = d4SnowWordsFast k := by
  have h := congrArg (List.map Prod.snd)
    (map_word_snowDoubleLevels_eq_unit d4CartanMatrix d4ReflMatrix (List.finRange 4)
      (fun _ ↦ (1 : ℤ)) k)
  rw [List.map_map, List.map_map] at h
  rw [d4SnowDoubleLevels_def, d4SnowWordsFast]
  exact h

private def d4SnowLevelsUpTo : ℕ → List (SnowDoubleElem (Fin 4) ℤ Unit) →
    List (List (List (Fin 4)))
  | 0, _ => []
  | n + 1, cur =>
    cur.map SnowDoubleElem.word ::
      d4SnowLevelsUpTo n (snowDoubleNextLevel d4CartanMatrix (fun _ ↦ ()) (List.finRange 4) cur)

private def d4SnowWordsCached : List (List (List (Fin 4))) :=
  d4SnowLevelsUpTo 13 [snowInitialElem (fun _ ↦ (1 : ℤ))]

private lemma d4SnowLevelsUpTo_eq (n m : ℕ) :
    d4SnowLevelsUpTo n
      (snowDoubleLevels d4CartanMatrix (fun _ ↦ ()) (List.finRange 4) (fun _ ↦ (1 : ℤ)) m) =
    (List.range n).map (fun i ↦ d4SnowWordsFast (m + i)) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [d4SnowLevelsUpTo, List.range_succ_eq_map, List.map_cons, Nat.add_zero]
    congr 1
    rw [show snowDoubleNextLevel d4CartanMatrix (fun _ ↦ ()) (List.finRange 4)
          (snowDoubleLevels d4CartanMatrix (fun _ ↦ ()) (List.finRange 4)
            (fun _ ↦ (1 : ℤ)) m) =
        snowDoubleLevels d4CartanMatrix (fun _ ↦ ()) (List.finRange 4)
          (fun _ ↦ (1 : ℤ)) (m + 1) from rfl,
      ih (m + 1), List.map_map]
    refine List.map_congr_left fun i _ ↦ ?_
    simp [Function.comp_apply, Nat.add_assoc, Nat.add_comm 1 i]

private lemma d4SnowWordsCached_eq :
    d4SnowWordsCached = (List.range 13).map d4SnowWordsFast := by
  have h := d4SnowLevelsUpTo_eq 13 0
  simp only [Nat.zero_add] at h
  exact h

private def d4LookupFrom13 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 : List (List (Fin 4))) :
    ℕ → List (List (Fin 4))
  | 0 => l0 | 1 => l1 | 2 => l2 | 3 => l3 | 4 => l4 | 5 => l5 | 6 => l6
  | 7 => l7 | 8 => l8 | 9 => l9 | 10 => l10 | 11 => l11 | 12 => l12 | _ => []

private def d4EntryBoolCheck (getLvl : ℕ → List (List (Fin 4))) (c : Fin 13)
    (e : List (Fin 4) × ℕ × ℕ) : Bool :=
  decide (e.2.1 = e.1.length) && decide (e.2.1 < 13) &&
    if c.val < 2 then
      decide (1 ≤ e.2.2) && decide ((getLvl e.2.1)[e.2.2 - 1]? = some e.1)
    else
      decide ((getLvl e.2.1)[e.2.2]? = some e.1)

private def d4CheckAllEntries : Bool :=
  match d4SnowWordsCached with
  | [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12] =>
    let getLvl := d4LookupFrom13 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12
    (List.finRange 13).all fun c ↦ (d4ConjClassTableEntries c).all (d4EntryBoolCheck getLvl c)
  | _ => false

private lemma d4CheckAllEntries_eq_true : d4CheckAllEntries = true := by decide

private lemma d4Entry_spec (c : Fin 13) {e : List (Fin 4) × ℕ × ℕ}
    (he : e ∈ d4ConjClassTableEntries c) :
    e.2.1 = e.1.length ∧ e.2.1 < 13 ∧
      (if c.val < 2 then 1 ≤ e.2.2 ∧ (d4SnowWordsFast e.2.1)[e.2.2 - 1]? = some e.1
       else (d4SnowWordsFast e.2.1)[e.2.2]? = some e.1) := by
  have hcert := d4CheckAllEntries_eq_true
  have hexp : d4SnowWordsCached =
      [d4SnowWordsFast 0, d4SnowWordsFast 1, d4SnowWordsFast 2, d4SnowWordsFast 3,
       d4SnowWordsFast 4, d4SnowWordsFast 5, d4SnowWordsFast 6, d4SnowWordsFast 7,
       d4SnowWordsFast 8, d4SnowWordsFast 9, d4SnowWordsFast 10, d4SnowWordsFast 11,
       d4SnowWordsFast 12] := by
    rw [d4SnowWordsCached_eq]
    rfl
  unfold d4CheckAllEntries at hcert
  rw [hexp] at hcert
  dsimp only at hcert
  have hc := ((List.all_eq_true.mp hcert) c (List.mem_finRange c))
  have he_ok := (List.all_eq_true.mp hc) e he
  simp only [d4EntryBoolCheck, Bool.and_eq_true, decide_eq_true_eq] at he_ok
  obtain ⟨⟨hlen, hlt13⟩, hidx⟩ := he_ok
  have hget : d4LookupFrom13 (d4SnowWordsFast 0) (d4SnowWordsFast 1) (d4SnowWordsFast 2)
      (d4SnowWordsFast 3) (d4SnowWordsFast 4) (d4SnowWordsFast 5) (d4SnowWordsFast 6)
      (d4SnowWordsFast 7) (d4SnowWordsFast 8) (d4SnowWordsFast 9) (d4SnowWordsFast 10)
      (d4SnowWordsFast 11) (d4SnowWordsFast 12) e.2.1 = d4SnowWordsFast e.2.1 := by
    have hk : e.2.1 < 13 := hlt13
    interval_cases e.2.1 <;> rfl
  refine ⟨hlen, hlt13, ?_⟩
  split_ifs with hc2 <;> simp only [hc2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, hget]
    at hidx ⊢ <;> exact hidx

/-- For every entry `(ω, lvl, printedIdx) ∈ d4ConjClassTableEntries c`, the printed `Level` column
equals the word length `ω.length` and satisfies `lvl < 13`. -/
theorem level_eq_length_of_mem_d4ConjClassTableEntries (c : Fin 13)
    {ω : List (Fin 4)} {lvl printedIdx : ℕ}
    (h : (ω, lvl, printedIdx) ∈ d4ConjClassTableEntries c) :
    lvl = ω.length ∧ lvl < 13 := by
  have hs := d4Entry_spec c h
  exact ⟨hs.1, hs.2.1⟩

/-- **Exact `0`-based cross-table lookup for conjugacy classes `2` through `12`**: for every
`c : Fin 13` with `2 ≤ c.val` (`179` entries across classes `2`–`12`) and every entry
`(ω, lvl, idx) ∈ d4ConjClassTableEntries c`, `idx` is a valid `0`-based index in
`d4SnowDoubleLevels lvl` whose record has reduced word `ω` (and group element `d4WordProd ω`). -/
theorem d4ConjClassTableEntries_zeroBased_lookup_of_two_le {c : Fin 13} (hc : 2 ≤ c.val)
    {ω : List (Fin 4)} {lvl idx : ℕ} (h : (ω, lvl, idx) ∈ d4ConjClassTableEntries c) :
    ∃ hlt : idx < (d4SnowDoubleLevels lvl).length,
      ((d4SnowDoubleLevels lvl)[idx]'hlt).word = ω ∧
        d4WordProd ((d4SnowDoubleLevels lvl)[idx]'hlt).word = d4WordProd ω := by
  have hs := (d4Entry_spec c h).2.2
  rw [ite_eq_right (not_lt.mpr hc)] at hs
  have hget : ((d4SnowDoubleLevels lvl).map SnowDoubleElem.word)[idx]? = some ω := by
    rw [map_word_d4SnowDoubleLevels_eq_fast]
    exact hs
  rw [List.getElem?_map] at hget
  rcases hopt : (d4SnowDoubleLevels lvl)[idx]? with _ | elem
  · simp [hopt] at hget
  · rw [hopt, Option.map_some, Option.some.injEq] at hget
    obtain ⟨hlt, helem⟩ := List.getElem?_eq_some_iff.mp hopt
    refine ⟨hlt, ?_, ?_⟩
    · rw [helem, hget]
    · rw [helem, hget]

/-- **`1`-based cross-table lookup for conjugacy classes `0` and `1`**: for `c : Fin 13` with
`c.val < 2` and `(ω, lvl, printedIdx) ∈ d4ConjClassTableEntries c`, `1 ≤ printedIdx` and
`printedIdx - 1` is the exact `0`-based index of `ω` in `d4SnowDoubleLevels lvl`. -/
theorem d4ConjClassTableEntries_oneBased_lookup_of_lt_two {c : Fin 13} (hc : c.val < 2)
    {ω : List (Fin 4)} {lvl printedIdx : ℕ}
    (h : (ω, lvl, printedIdx) ∈ d4ConjClassTableEntries c) :
    1 ≤ printedIdx ∧ ∃ hlt : printedIdx - 1 < (d4SnowDoubleLevels lvl).length,
      (printedIdx - 1) + 1 = printedIdx ∧
        ((d4SnowDoubleLevels lvl)[printedIdx - 1]'hlt).word = ω := by
  have hs := (d4Entry_spec c h).2.2
  rw [ite_eq_left hc] at hs
  dsimp only at hs
  obtain ⟨hpos, hget0⟩ := hs
  have hget : ((d4SnowDoubleLevels lvl).map SnowDoubleElem.word)[printedIdx - 1]? = some ω := by
    rw [map_word_d4SnowDoubleLevels_eq_fast]
    exact hget0
  rw [List.getElem?_map] at hget
  rcases hopt : (d4SnowDoubleLevels lvl)[printedIdx - 1]? with _ | elem
  · simp [hopt] at hget
  · rw [hopt, Option.map_some, Option.some.injEq] at hget
    obtain ⟨hlt, helem⟩ := List.getElem?_eq_some_iff.mp hopt
    refine ⟨hpos, hlt, by omega, ?_⟩
    rw [helem, hget]

/-- Normalized `0`-based level index associated to a printed `N^o in Level` entry of conjugacy class
`c : Fin 13` (`printedIdx - 1` on `1`-based classes `0, 1`, and `printedIdx` on `0`-based classes
`2..12`). -/
def d4NormalizedLevelIndex (c : Fin 13) (printedIdx : ℕ) : ℕ :=
  if c.val < 2 then printedIdx - 1 else printedIdx

/-- Definitional unfolding of `d4NormalizedLevelIndex`. -/
lemma d4NormalizedLevelIndex_def (c : Fin 13) (printedIdx : ℕ) :
    d4NormalizedLevelIndex c printedIdx = if c.val < 2 then printedIdx - 1 else printedIdx := (rfl)

/-- **Unified cross-table lookup across all $13$ conjugacy classes ($192$ entries)**: for every
`c : Fin 13` and `(ω, lvl, printedIdx) ∈ d4ConjClassTableEntries c`, `d4NormalizedLevelIndex c
printedIdx` indexes into `d4SnowDoubleLevels lvl` and recovers `ω`. -/
theorem d4ConjClassTableEntries_normalized_lookup (c : Fin 13) {ω : List (Fin 4)}
    {lvl printedIdx : ℕ} (h : (ω, lvl, printedIdx) ∈ d4ConjClassTableEntries c) :
    ∃ hlt : d4NormalizedLevelIndex c printedIdx < (d4SnowDoubleLevels lvl).length,
      ((d4SnowDoubleLevels lvl)[d4NormalizedLevelIndex c printedIdx]'hlt).word = ω := by
  by_cases hc : c.val < 2
  · obtain ⟨_, hlt, _, hw⟩ := d4ConjClassTableEntries_oneBased_lookup_of_lt_two hc h
    simpa [d4NormalizedLevelIndex_def, hc] using ⟨hlt, hw⟩
  · obtain ⟨hlt, hw, _⟩ := d4ConjClassTableEntries_zeroBased_lookup_of_two_le (not_lt.mp hc) h
    simpa [d4NormalizedLevelIndex_def, hc] using ⟨hlt, hw⟩

/-- Every reduced word `ω ∈ d4ConjClassTableWords c` across all $13$ conjugacy classes of $W(D_4)$
is literally a Snow-canonical reduced word generated at level `ω.length` of `d4SnowDoubleLevels`. -/
theorem mem_map_word_d4SnowDoubleLevels_of_mem_tableWords (c : Fin 13) {ω : List (Fin 4)}
    (hω : ω ∈ d4ConjClassTableWords c) :
    ω ∈ (d4SnowDoubleLevels ω.length).map SnowDoubleElem.word := by
  rw [← map_fst_d4ConjClassTableEntries c] at hω
  obtain ⟨⟨ω', lvl, printedIdx⟩, hentry, hω_eq⟩ := List.mem_map.mp hω
  dsimp only at hω_eq
  subst hω_eq
  have hlvl := (level_eq_length_of_mem_d4ConjClassTableEntries c hentry).1
  obtain ⟨hlt, hw⟩ := d4ConjClassTableEntries_normalized_lookup c hentry
  rw [← hlvl]
  exact List.mem_map.mpr ⟨(d4SnowDoubleLevels lvl)[d4NormalizedLevelIndex c printedIdx]'hlt,
    List.getElem_mem hlt, hw⟩

/-- **Out-of-bounds witness for conjugacy class `0`**: the unique entry `([], 0, 1)` of class `0`
prints `N^o in Level = 1` (`1`-based), whereas `d4SnowDoubleLevels 0` has length `1` (`0`-based
index `0` only). -/
theorem d4ConjClass0_printedIdx_out_of_bounds :
    ([], 0, 1) ∈ d4ConjClassTableEntries 0 ∧ ¬ 1 < (d4SnowDoubleLevels 0).length := by
  refine ⟨by decide, ?_⟩
  rw [d4SnowDoubleLevels_zero, List.length_singleton]
  omega

/-- **Out-of-bounds witnesses for conjugacy class `1`**: class `1` prints `([3], 1, 4)` ($s_4$ at
level `1`, `N^o = 4`) and `([3, 1, 3], 3, 16)` ($s_4 s_2 s_4$ at level `3`, `N^o = 16`), whereas
`(d4SnowDoubleLevels 1).length = 4` (`0..3`) and `(d4SnowDoubleLevels 3).length = 16` (`0..15`). -/
theorem d4ConjClass1_printedIdx_out_of_bounds :
    ([3], 1, 4) ∈ d4ConjClassTableEntries 1 ∧ ¬ 4 < (d4SnowDoubleLevels 1).length ∧
      ([3, 1, 3], 3, 16) ∈ d4ConjClassTableEntries 1 ∧ ¬ 16 < (d4SnowDoubleLevels 3).length := by
  have hl1 : (d4SnowDoubleLevels 1).length = 4 := by
    have h := congrArg (fun L : List ℕ ↦ L[1]?) map_length_d4SnowDoubleLevels
    rw [d4SnowLevelSizes_def] at h
    simpa using h
  have hl3 : (d4SnowDoubleLevels 3).length = 16 := by
    have h := congrArg (fun L : List ℕ ↦ L[3]?) map_length_d4SnowDoubleLevels
    rw [d4SnowLevelSizes_def] at h
    simpa using h
  exact ⟨by decide, by omega, by decide, by omega⟩

/-- **Label-collision witness between `1`-based class `1` and `0`-based class `6`**: at level `3`,
class `1` prints `(3, 6)` for `[1, 0, 1]` ($s_2 s_1 s_2$, at `0`-based index `5`), while class `6`
prints `(3, 6)` for `[2, 0, 1]` ($s_3 s_1 s_2$, at `0`-based index `6`), spelling distinct elements
in $W(D_4)$. -/
theorem d4ConjClass1_class6_level3_idx6_collision :
    ([1, 0, 1], 3, 6) ∈ d4ConjClassTableEntries 1 ∧
      ([2, 0, 1], 3, 6) ∈ d4ConjClassTableEntries 6 ∧
      ((d4SnowDoubleLevels 3).map SnowDoubleElem.word)[5]? = some [1, 0, 1] ∧
      ((d4SnowDoubleLevels 3).map SnowDoubleElem.word)[6]? = some [2, 0, 1] ∧
      d4WordProd [1, 0, 1] ≠ d4WordProd [2, 0, 1] := by
  have he1 : ([1, 0, 1], 3, 6) ∈ d4ConjClassTableEntries 1 := by decide
  have he6 : ([2, 0, 1], 3, 6) ∈ d4ConjClassTableEntries 6 := by decide
  obtain ⟨_, hlt1, _, hw1⟩ := d4ConjClassTableEntries_oneBased_lookup_of_lt_two (by decide) he1
  obtain ⟨hlt6, hw6, _⟩ := d4ConjClassTableEntries_zeroBased_lookup_of_two_le (by decide) he6
  refine ⟨he1, he6, ?_, ?_, ?_⟩
  · rw [List.getElem?_map, List.getElem?_eq_getElem hlt1, Option.map_some, hw1]
  · rw [List.getElem?_map, List.getElem?_eq_getElem hlt6, Option.map_some, hw6]
  · intro heq
    have ho1 := orderOf_d4WordProd_of_mem_tableWords (c := 1)
      (by decide : [1, 0, 1] ∈ d4ConjClassTableWords 1)
    have ho6 := orderOf_d4WordProd_of_mem_tableWords (c := 6)
      (by decide : [2, 0, 1] ∈ d4ConjClassTableWords 6)
    rw [heq, ho6] at ho1
    exact absurd ho1 (by decide)

/-- Flattened list of all $192$ normalized `(level, indexInLevel)` coordinates across the $13$
conjugacy-class tables of $W(D_4)$. -/
def d4AllConjClassNormalizedLocations : List (ℕ × ℕ) :=
  (List.finRange 13).flatMap fun c ↦
    (d4ConjClassTableLocations c).map fun p ↦ (p.1, d4NormalizedLevelIndex c p.2)

private noncomputable def d4SlotToWeyl (p : ℕ × ℕ) : d4RootDatum.weylGroup :=
  if h : p.2 < (d4SnowDoubleLevels p.1).length then
    d4WordProd ((d4SnowDoubleLevels p.1)[p.2]'h).word
  else 1

private lemma map_d4SlotToWeyl_locations (c : Fin 13) :
    ((d4ConjClassTableLocations c).map
        (fun p ↦ (p.1, d4NormalizedLevelIndex c p.2))).map d4SlotToWeyl =
      (d4ConjClassTableWords c).map d4WordProd := by
  have hsnd : (d4ConjClassTableEntries c).map Prod.snd = d4ConjClassTableLocations c := by
    rw [d4ConjClassTableEntries_def, List.map_snd_zip]
    rw [length_d4ConjClassTableWords, length_d4ConjClassTableLocations]
  rw [← hsnd, ← map_fst_d4ConjClassTableEntries c, List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun e he ↦ ?_
  rcases e with ⟨ω, lvl, printedIdx⟩
  obtain ⟨hlt, hw⟩ := d4ConjClassTableEntries_normalized_lookup c he
  simp only [Function.comp_apply, d4SlotToWeyl, dite_eq_left hlt, hw]

/-- All $192$ normalized `(level, indexInLevel)` coordinates across the $13$ conjugacy classes are
pairwise distinct and have total count $192$. -/
theorem nodup_d4AllConjClassNormalizedLocations :
    d4AllConjClassNormalizedLocations.length = 192 ∧ d4AllConjClassNormalizedLocations.Nodup := by
  have hlen : d4AllConjClassNormalizedLocations.length = 192 := by
    rw [d4AllConjClassNormalizedLocations, List.length_flatMap]
    simp only [List.length_map, length_d4ConjClassTableLocations]
    rw [← Fin.sum_univ_def, sum_d4ConjClassSize]
  refine ⟨hlen, ?_⟩
  apply List.Nodup.of_map d4SlotToWeyl
  rw [d4AllConjClassNormalizedLocations, List.map_flatMap]
  simp_rw [map_d4SlotToWeyl_locations]
  rw [List.nodup_flatMap]
  refine ⟨fun c _ ↦ nodup_map_d4WordProd_d4ConjClassTableWords c, ?_⟩
  refine (List.nodup_finRange 13).pairwise_of_forall_ne fun c₁ _ c₂ _ hne ↦ ?_
  rw [Function.onFun, List.disjoint_left]
  intro w hw₁ hw₂
  rw [mem_map_d4WordProd_d4ConjClassTableWords_iff] at hw₁ hw₂
  exact not_isConj_d4ConjClassRep_of_ne hne (hw₁.trans hw₂.symm)

/-- The $192$ normalized `(level, indexInLevel)` coordinates from the $13$ conjugacy-class tables
exhaust every valid `(lvl, idx)` slot of `d4SnowDoubleLevels` across levels `0 ≤ lvl < 13`. -/
theorem mem_d4AllConjClassNormalizedLocations_iff (lvl idx : ℕ) :
    (lvl, idx) ∈ d4AllConjClassNormalizedLocations ↔
      lvl < 13 ∧ idx < (d4SnowDoubleLevels lvl).length := by
  classical
  let allSlots : List (ℕ × ℕ) :=
    (List.range 13).flatMap fun k ↦
      (List.range (d4SnowDoubleLevels k).length).map fun i ↦ (k, i)
  have hall_mem : ∀ p : ℕ × ℕ, p ∈ allSlots ↔ p.1 < 13 ∧ p.2 < (d4SnowDoubleLevels p.1).length := by
    rintro ⟨k, i⟩
    simp only [allSlots, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    exact ⟨fun ⟨k', hk', i', hi', hk_eq, hi_eq⟩ ↦ ⟨hk_eq ▸ hk', hk_eq ▸ hi_eq ▸ hi'⟩,
      fun ⟨hk, hi⟩ ↦ ⟨k, hk, i, hi, rfl, rfl⟩⟩
  have hsub_dir : ∀ p ∈ d4AllConjClassNormalizedLocations, p ∈ allSlots := by
    intro p hp
    rw [d4AllConjClassNormalizedLocations, List.mem_flatMap] at hp
    obtain ⟨c, -, hp_c⟩ := hp
    rw [List.mem_map] at hp_c
    obtain ⟨⟨lvl', printedIdx⟩, hloc, rfl⟩ := hp_c
    have hsnd : (d4ConjClassTableEntries c).map Prod.snd = d4ConjClassTableLocations c := by
      rw [d4ConjClassTableEntries_def, List.map_snd_zip]
      rw [length_d4ConjClassTableWords, length_d4ConjClassTableLocations]
    rw [← hsnd, List.mem_map] at hloc
    obtain ⟨⟨ω, lvl'', idx''⟩, hentry, heq⟩ := hloc
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hlvl := (level_eq_length_of_mem_d4ConjClassTableEntries c hentry).2
    obtain ⟨hlt, _⟩ := d4ConjClassTableEntries_normalized_lookup c hentry
    exact (hall_mem _).mpr ⟨hlvl, hlt⟩
  have hall_nodup : allSlots.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun k _ ↦ List.nodup_range.map (fun i₁ i₂ h ↦ (Prod.mk.inj h).2), ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun k₁ _ k₂ _ hne ↦ ?_
    rw [Function.onFun, List.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨i₁, -, rfl⟩ := List.mem_map.mp hp₁
    obtain ⟨i₂, -, heq⟩ := List.mem_map.mp hp₂
    exact hne (Prod.mk.inj heq).1.symm
  have hall_len : allSlots.length = 192 := by
    rw [List.length_flatMap]
    simp only [List.length_map, List.length_range]
    exact sum_length_d4SnowDoubleLevels
  obtain ⟨hn_len, hn_nodup⟩ := nodup_d4AllConjClassNormalizedLocations
  have hfin : d4AllConjClassNormalizedLocations.toFinset = allSlots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      exact List.mem_toFinset.mpr (hsub_dir p (List.mem_toFinset.mp hp))
    · rw [List.toFinset_card_of_nodup hn_nodup, List.toFinset_card_of_nodup hall_nodup,
        hn_len, hall_len]
  rw [← List.mem_toFinset, hfin, List.mem_toFinset, hall_mem]

end Papers.arxiv_2212_03156
