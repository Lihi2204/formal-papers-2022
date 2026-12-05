module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Alberto Ravagnani,
   Emina Soljanin, "Dual-Code Bounds on Multiple Concurrent (Local) Data Recovery",
   arXiv:2201.07503 (v1), https://arxiv.org/abs/2201.07503. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07503.Examples

/-!
# Counterexamples and Sharp Repairs for Source Discrepancies in `arXiv:2201.07503v1`

This module exhibits compiling counterexamples on genuine systematic MDS generator matrices
satisfying all standing hypotheses of Alfarano, Ravagnani, and Soljanin (`arXiv:2201.07503v1`),
and connects them to the sharp repaired theorems in `FirstDualBound.lean` and `Examples.lean`.

## Main declarations

- `Papers.arxiv_2201_07503.mdsEx53Matrix`,
  `Papers.arxiv_2201_07503.counterexample_prop_dualcodewords_and_cor_size_recovery`: explicit
  systematic `[5, 3]_5` MDS generator matrix (`d^⊥ = 4`) and recovery set `R = {0, 1} ∈ R_0^{all}`
  (`{1, 2}` in 1-based indexing) refuting the literal `R = {i}` clause in Proposition
  `prop:dualcodewords` and Corollary `cor:size_recovery` (`forarxiv.tex:503-528`).
- `Papers.arxiv_2201_07503.counterexample_ex_MDScode_superset`: explicit witness `{0, 1}`
  (`{1, 2}` in 1-based indexing) belonging to both `R_0^{all}` and `R_1^{all}` for the `[4, 2]_3`
  matrix of Example `ex:MDScode` (`forarxiv.tex:302-305`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2201_07503

section Erratum1PropDualCodewordsAndCorSizeRecovery

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- A systematic `[5, 3]_5` MDS generator matrix
`G = [[1, 0, 0, 1, 1], [0, 1, 0, 1, 2], [0, 0, 1, 1, 3]]` over `F_5`, satisfying all standing
hypotheses of `arXiv:2201.07503v1` (`rank G = 3 = k`, systematic, no all-zero columns). -/
def mdsEx53Matrix : Matrix (Fin 3) (Fin 5) (ZMod 5) :=
  Matrix.of fun i j ↦
    ![![1, 0, 0, 1, 1],
      ![0, 1, 0, 1, 2],
      ![0, 0, 1, 1, 3]] i j

/-- `mdsEx53Matrix` is systematic (`G = (I_3 | P)`). -/
theorem mdsEx53Matrix_isSystematic : IsSystematic (by decide : 3 ≤ 5) mdsEx53Matrix := by
  intro i
  ext r
  fin_cases i <;> fin_cases r <;> decide

/-- `mdsEx53Matrix` has full row rank `3`. -/
theorem mdsEx53Matrix_rank : mdsEx53Matrix.rank = 3 :=
  mdsEx53Matrix_isSystematic.rank_eq

/-- Every 3 columns of `mdsEx53Matrix` are linearly independent, so it generates an MDS code. -/
theorem mdsEx53Matrix_isMDS : TauCeti.IsMDS mdsEx53Matrix.generatedBy := by
  classical
  have hfinrank : Module.finrank (ZMod 5) mdsEx53Matrix.generatedBy = 3 := by
    rw [Matrix.finrank_generatedBy, mdsEx53Matrix_rank]
  have hbot : mdsEx53Matrix.generatedBy ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfinrank
    omega
  rw [TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
    hbot (Matrix.isGeneratorMatrix_generatedBy _) mdsEx53Matrix_isSystematic.linearIndependent_row]
  intro s hs
  rw [hfinrank] at hs
  have hcard : s.toFinset.card = 3 := by
    rw [← Set.ncard_eq_toFinset_card']
    exact hs
  have hcol : ∀ (a b c : Fin 5), a ≠ b → a ≠ c → b ≠ c → ∀ (u v w : ZMod 5),
      u • mdsEx53Matrix.col a + v • mdsEx53Matrix.col b + w • mdsEx53Matrix.col c = 0 →
      u = 0 ∧ v = 0 ∧ w = 0 := by
    decide
  rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, hset⟩
  have hs_eq : s = ({a, b, c} : Set (Fin 5)) := by
    have hcoe :
        ((s.toFinset : Set (Fin 5))) = (({a, b, c} : Finset (Fin 5)) : Set (Fin 5)) :=
      congrArg (fun t : Finset (Fin 5) ↦ (t : Set (Fin 5))) hset
    simpa using hcoe
  rw [hs_eq, linearIndepOn_iff]
  intro l hl hsum
  simp only [Finsupp.mem_supported] at hl
  have hbc_not : b ∉ ({c} : Finset (Fin 5)) := Finset.notMem_singleton.mpr hbc
  have ha_not : a ∉ insert b ({c} : Finset (Fin 5)) := by simp [hab, hac]
  have hsum3 :
      l a • mdsEx53Matrix.col a + l b • mdsEx53Matrix.col b + l c • mdsEx53Matrix.col c = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
    have hsub : l.support ⊆ ({a, b, c} : Finset (Fin 5)) := by
      intro x hx
      have hx' := hl hx
      simpa using hx'
    rw [Finset.sum_subset hsub (fun x _ hx_not ↦ by
      simp [Finsupp.notMem_support_iff.mp hx_not]),
      Finset.sum_insert ha_not, Finset.sum_insert hbc_not, Finset.sum_singleton,
      ← add_assoc] at hsum
    exact hsum
  obtain ⟨hla, hlb, hlc⟩ := hcol a b c hab hac hbc (l a) (l b) (l c) hsum3
  ext x
  by_cases hx : x ∈ ({a, b, c} : Set (Fin 5))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · have hx_not : x ∉ l.support := fun hmem ↦ hx (hl hmem)
    exact Finsupp.notMem_support_iff.mp hx_not

/-- The Euclidean dual of `mdsEx53Matrix.generatedBy` has minimum distance `d^⊥ = 4` (`k + 1`). -/
theorem mdsEx53Matrix_dualDistance : dualDistance mdsEx53Matrix = 4 := by
  have hfinrank : Module.finrank (ZMod 5) mdsEx53Matrix.generatedBy = 3 := by
    rw [Matrix.finrank_generatedBy, mdsEx53Matrix_rank]
  have htop : mdsEx53Matrix.generatedBy ≠ ⊤ := by
    intro htop
    have h := congrArg (fun C : TauCeti.LinearCode (ZMod 5) (Fin 5) ↦
      Module.finrank (ZMod 5) C) htop
    rw [hfinrank, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  have hdual_dim : Module.finrank (ZMod 5) mdsEx53Matrix.generatedBy.euclideanDual = 2 := by
    have hdim := Submodule.finrank_add_finrank_euclideanDual mdsEx53Matrix.generatedBy
    rw [hfinrank, Fintype.card_fin] at hdim
    omega
  have hmds_dual : TauCeti.IsMDS mdsEx53Matrix.generatedBy.euclideanDual :=
    mdsEx53Matrix_isMDS.euclideanDual htop
  have hd := hmds_dual.hammingMinDist_eq
  rw [hdual_dim, Fintype.card_fin] at hd
  simpa [dualDistance_def] using hd

/-- **Counterexample to the literal `R = {i}` clause in Proposition `prop:dualcodewords` and
Corollary `cor:size_recovery` (`arXiv:2201.07503v1`, `forarxiv.tex:503-528`).**

For the systematic `[5, 3]_5` MDS generator matrix `mdsEx53Matrix` (`d^⊥ = 4`), the non-minimal
superset `R = {0, 1}` (`{1, 2}` in 1-based indexing) belongs to `R_0^{all}`, yet:
1. `R ≠ {0}`,
2. there is no dual codeword `x ∈ C^⊥` with `support x ⊆ R ∪ {0}` and `0 ∈ support x` (since any
   nonzero dual codeword has weight at least `d^⊥ = 4 > 2`), and
3. `|R| = 2 < 3 = d^⊥ - 1`.

The sharp repaired statements hold for `R ∈ R_i^{all}` with `i ∈ R` in place of `R = {i}`
(`isRecoverySet_iff_mem_or_exists_dual`, `mem_or_sub_le_card_of_isRecoverySet`) and hold verbatim
with `R = {i}` for minimal recovery sets `R ∈ R_i^{min}`
(`isMinimalRecoverySet_iff_eq_singleton_or_exists_dual`,
`eq_singleton_or_sub_le_card_of_isMinimalRecoverySet`). -/
theorem counterexample_prop_dualcodewords_and_cor_size_recovery :
    let R : Finset (Fin 5) := {0, 1}
    IsSystematic (by decide : 3 ≤ 5) mdsEx53Matrix ∧
      mdsEx53Matrix.rank = 3 ∧
      dualDistance mdsEx53Matrix = 4 ∧
      R ∈ allRecoverySetFinset mdsEx53Matrix 0 ∧
      R ≠ ({0} : Finset (Fin 5)) ∧
      ¬ (∃ x ∈ mdsEx53Matrix.generatedBy.euclideanDual,
          Function.support x ⊆ (insert (0 : Fin 5) R : Set (Fin 5)) ∧
            (0 : Fin 5) ∈ Function.support x) ∧
      R.card < dualDistance mdsEx53Matrix - 1 := by
  dsimp only
  refine ⟨mdsEx53Matrix_isSystematic, mdsEx53Matrix_rank, mdsEx53Matrix_dualDistance,
    ?_, by decide, ?_, ?_⟩
  · rw [mem_allRecoverySetFinset_iff]
    exact (isRecoverySet_iff_mem_or_exists_dual mdsEx53Matrix_isSystematic
      (i := 0) (R := {0, 1})).mpr (Or.inl (by decide))
  · rintro ⟨x, hx_dual, hx_supp, hx0⟩
    have hx_ne : x ≠ 0 := Function.ne_iff.mpr ⟨0, Function.mem_support.mp hx0⟩
    have hd_le : 4 ≤ hammingNorm x := by
      rw [← mdsEx53Matrix_dualDistance]
      exact Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hx_dual hx_ne
    have hwt_le : hammingNorm x ≤ 2 := by
      rw [TauCeti.hammingNorm_eq_ncard_support]
      have hset :
          (insert (0 : Fin 5) ({0, 1} : Finset (Fin 5)) : Set (Fin 5)) =
            (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) := by
        ext u; simp
      have hnc := Set.ncard_le_ncard hx_supp
      rw [hset, Set.ncard_coe_finset] at hnc
      exact hnc.trans (by decide)
    omega
  · rw [mdsEx53Matrix_dualDistance]
    decide

end Erratum1PropDualCodewordsAndCorSizeRecovery

section Erratum2ExampleMDSCode

/-- **Counterexample to the enumeration of `R_1^{all}` and `R_2^{all}` in Example `ex:MDScode`
(`arXiv:2201.07503v1`, `forarxiv.tex:302-305`).**

For `mdsEx42Matrix` (`G = [[1, 0, 1, 1], [0, 1, 2, 1]] ∈ F_3^{2×4}`), the set `R = {0, 1}`
(`{1, 2}` in 1-based indexing) belongs to both `R_0^{all}` and `R_1^{all}` (and each `R_i^{all}`
has cardinality `12`, not `5`), whereas the paper's 5-element lists omit all non-singleton
supersets containing `{i}` (such as `{1, 2}`). -/
theorem counterexample_ex_MDScode_superset :
    let R : Finset (Fin 4) := {0, 1}
    R ∈ allRecoverySetFinset mdsEx42Matrix 0 ∧
      R ∈ allRecoverySetFinset mdsEx42Matrix 1 ∧
      (allRecoverySetFinset mdsEx42Matrix 0).card = 12 ∧
      (allRecoverySetFinset mdsEx42Matrix 1).card = 12 := by
  dsimp only
  rw [mdsEx42Matrix_allRecovery_zero, mdsEx42Matrix_allRecovery_one]
  decide

end Erratum2ExampleMDSCode

end Papers.arxiv_2201_07503
