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

public import Papers.arxiv_2201_07503.FirstDualBound

/-!
# Extended Dual Parameters and Second Dual Distance Bound

This module formalizes Subsection IV-B of Alfarano, Ravagnani, and Soljanin
(`arXiv:2201.07503v1`), introducing the extended generator matrices `G_i = (G | e_i^T)` and their
dual support-weight parameters `Γ_i, γ_i, δ_i^1, δ_i^2, ω_i`, proving the dual-codeword
characterization of recovery sets for arbitrary (possibly non-systematic) matrices, establishing
the Second Dual Distance Bound on the service rate region, and proving that it specializes to the
First Dual Distance Bound when `G` is systematic and `d^⊥ ≥ 3`.

## Main declarations

- `Papers.arxiv_2201_07503.extendedGenMatrix`: the `k × (n + 1)` matrix `G_i = (G | e_i^T)`.
- `Papers.arxiv_2201_07503.dualExtendedSupportWeights`,
  `Papers.arxiv_2201_07503.gammaParam`, `Papers.arxiv_2201_07503.deltaOneParam`,
  `Papers.arxiv_2201_07503.deltaTwoParam`, `Papers.arxiv_2201_07503.omegaParam`: the
  structural dual support-weight parameters `Γ_i`, `γ_i`, `δ_i^1`, `δ_i^2`, and `ω_i`.
- `Papers.arxiv_2201_07503.isRecoverySet_iff_exists_extended_dual`,
  `Papers.arxiv_2201_07503.deltaOneParam_sub_one_le_card_of_isRecoverySet`: characterization of
  recovery sets via `C_i^⊥` and cardinality lower bound `|R| ≥ δ_i^1 - 1`.
- `Papers.arxiv_2201_07503.omegaParam_eq_card_minWeightRecoverySets`: exact count of recovery
  sets of minimum cardinality `δ_i^1 - 1` equal to `ω_i`.
- `Papers.arxiv_2201_07503.second_dual_distance_bound`: the Second Dual Distance Bound
  `∑ i, ((δ_i^2 - 1)(λ_i - ω_i * min λ_i 1) + (δ_i^1 - 1) * ω_i * min λ_i 1) ≤ n`.
- `Papers.arxiv_2201_07503.systematic_params_of_three_le_dualDistance`,
  `Papers.arxiv_2201_07503.first_dual_distance_bound_of_second_bound`: specialization to
  systematic `G` with `d^⊥ ≥ 3`.

## Source correspondence

- `forarxiv.tex` (`arXiv:2201.07503v1`):
  - Subsection IV-B, Notation: `extendedGenMatrix`,
    `dualExtendedSupportWeights`, `gammaParam`, `deltaOneParam`, `deltaTwoParam`, `omegaParam`.
  - Subsection IV-B, Proposition:
    `isRecoverySet_iff_exists_extended_dual`, `deltaOneParam_sub_one_le_card_of_isRecoverySet`.
  - Subsection IV-B, Theorem (, Second Dual Distance Bound):
    `second_dual_distance_bound`.
  - Subsection IV-B, Proposition (lines 750–753): `systematic_params_of_three_le_dualDistance`.
  - Subsection IV-B, reduction (lines 746–748): `first_dual_distance_bound_of_second_bound`.

## Formalization Notes

None for the definitions and theorems in this module.
-/

@[expose] public section

open scoped Matrix
open TauCeti (hammingNorm_eq_ncard_support)

namespace Papers.arxiv_2201_07503

section ExtendedGeneratorMatrix

variable {F : Type*} [Field F] {k n : ℕ}

/-- The extended `k × (n + 1)` generator matrix `G_i = (G | e_i^T)` obtained by appending the
`i`th standard basis column vector to `G`. -/
def extendedGenMatrix (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    Matrix (Fin k) (Fin (n + 1)) F :=
  Matrix.of fun r j ↦ Fin.lastCases ((Pi.single i (1 : F) : Fin k → F) r) (fun j' ↦ G r j') j

/-- Definitional unfolding of `extendedGenMatrix`. -/
lemma extendedGenMatrix_def (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    extendedGenMatrix G i =
      Matrix.of fun r j ↦
        Fin.lastCases ((Pi.single i (1 : F) : Fin k → F) r) (fun j' ↦ G r j') j := rfl

/-- Entry of `extendedGenMatrix G i` in the appended column `Fin.last n`. -/
@[simp, grind =] lemma extendedGenMatrix_apply_last (G : Matrix (Fin k) (Fin n) F)
    (i r : Fin k) :
    extendedGenMatrix G i r (Fin.last n) = (Pi.single i (1 : F) : Fin k → F) r := by
  simp [extendedGenMatrix_def]

/-- Entry of `extendedGenMatrix G i` in an original column `Fin.castSucc j`. -/
@[simp, grind =] lemma extendedGenMatrix_apply_castSucc (G : Matrix (Fin k) (Fin n) F)
    (i r : Fin k) (j : Fin n) :
    extendedGenMatrix G i r (Fin.castSucc j) = G r j := by
  simp [extendedGenMatrix_def]

/-- The last column of `extendedGenMatrix G i` is `Pi.single i 1`. -/
@[simp, grind =] lemma extendedGenMatrix_col_last (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    (extendedGenMatrix G i).col (Fin.last n) = Pi.single i (1 : F) := by
  ext r; simp

/-- The `Fin.castSucc j`-th column of `extendedGenMatrix G i` is `G.col j`. -/
@[simp, grind =] lemma extendedGenMatrix_col_castSucc (G : Matrix (Fin k) (Fin n) F)
    (i : Fin k) (j : Fin n) :
    (extendedGenMatrix G i).col (Fin.castSucc j) = G.col j := by
  ext r; simp

/-- Membership in `(extendedGenMatrix G i).generatedBy.euclideanDual` unpacked by coordinates. -/
theorem mem_euclideanDual_extendedGenMatrix_iff {G : Matrix (Fin k) (Fin n) F} {i : Fin k}
    {x : Fin (n + 1) → F} :
    x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual ↔
      G *ᵥ (fun j : Fin n ↦ x (Fin.castSucc j)) + x (Fin.last n) • Pi.single i (1 : F) = 0 := by
  rw [mem_euclideanDual_generatedBy_iff]
  constructor
  · intro hx
    ext r
    have hr := congrFun hx r
    rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_castSucc] at hr
    simpa [Matrix.mulVec_apply, dotProduct, mul_comm] using hr
  · intro hx
    ext r
    have hr := congrFun hx r
    rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_castSucc]
    simpa [Matrix.mulVec_apply, dotProduct, mul_comm] using hr

/-- **Characterization of recovery sets via `C_i^⊥`.**
For any `G` and `i : Fin k`, `R` is a recovery set for `i` iff there exists
`x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual` with `x (Fin.last n) ≠ 0` and
`supp(x) ⊆ {Fin.last n} ∪ Fin.castSucc '' R`. -/
theorem isRecoverySet_iff_exists_extended_dual (G : Matrix (Fin k) (Fin n) F)
    (i : Fin k) (R : Finset (Fin n)) :
    TauCeti.IsRecoverySet G i R ↔
      ∃ x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual,
        Function.support x ⊆
            insert (Fin.last n) (Fin.castSucc '' (R : Set (Fin n))) ∧
          x (Fin.last n) ≠ 0 := by
  classical
  constructor
  · intro hR
    obtain ⟨c, hc⟩ := TauCeti.isRecoverySet_iff_exists_sum_smul.mp hR
    let x : Fin (n + 1) → F :=
      Fin.lastCases (-1 : F) (fun j ↦ if j ∈ R then c j else 0)
    refine ⟨x, ?_, ?_, ?_⟩
    · rw [mem_euclideanDual_extendedGenMatrix_iff]
      ext r
      simp only [Pi.zero_apply]
      have hcr : (∑ j ∈ R, c j * G r j) = (Pi.single i (1 : F) : Fin k → F) r := by
        have hcr' := congrFun hc r
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] using hcr'
      have hmul :
          (G *ᵥ (fun j : Fin n ↦ x (Fin.castSucc j))) r = ∑ j ∈ R, c j * G r j := by
        simp only [Matrix.mulVec_apply, dotProduct, x, Fin.lastCases_castSucc]
        rw [← Finset.sum_subset (Finset.subset_univ R)]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [hj, mul_comm]
        · intro j _ hjR
          simp [hjR]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmul, x, Fin.lastCases_last, hcr]
      ring
    · intro u hu
      rw [Function.mem_support] at hu
      refine Fin.lastCases (fun _ ↦ Set.mem_insert _ _) (fun j hj ↦ ?_) u hu
      simp only [x, Fin.lastCases_castSucc, ne_eq, ite_eq_right_iff, Classical.not_imp] at hj
      exact Set.mem_insert_of_mem _ ⟨j, Finset.mem_coe.mpr hj.1, rfl⟩
    · simp [x]
  · rintro ⟨x, hx_dual, hx_supp, hx_last⟩
    rw [TauCeti.isRecoverySet_iff_exists_sum_smul]
    rw [mem_euclideanDual_extendedGenMatrix_iff] at hx_dual
    refine ⟨fun j ↦ -(x (Fin.last n))⁻¹ * x (Fin.castSucc j), ?_⟩
    have hsum_univ :
        ∑ j : Fin n, x (Fin.castSucc j) • G.col j =
          -(x (Fin.last n) • Pi.single i (1 : F)) := by
      have h0 :
          (∑ j : Fin n, x (Fin.castSucc j) • G.col j) +
            x (Fin.last n) • Pi.single i (1 : F) = 0 := by
        ext r
        have hr := congrFun hx_dual r
        simpa [Matrix.mulVec_apply, dotProduct, Finset.sum_apply, mul_comm] using hr
      exact eq_neg_of_add_eq_zero_left h0
    have hsum_R :
        ∑ j ∈ R, x (Fin.castSucc j) • G.col j = ∑ j : Fin n, x (Fin.castSucc j) • G.col j := by
      refine Finset.sum_subset (Finset.subset_univ R) fun j _ hjR ↦ ?_
      have hxj0 : x (Fin.castSucc j) = 0 := by
        by_contra hxj
        have hmem := hx_supp (Function.mem_support.mpr hxj)
        simp only [Set.mem_insert_iff, Fin.castSucc_ne_last, Set.mem_image, Finset.mem_coe,
          Fin.castSucc_inj, exists_eq_right, false_or] at hmem
        exact hjR hmem
      simp [hxj0]
    calc ∑ j ∈ R, (-(x (Fin.last n))⁻¹ * x (Fin.castSucc j)) • G.col j
        = (-(x (Fin.last n))⁻¹) • ∑ j ∈ R, x (Fin.castSucc j) • G.col j := by
          simp_rw [← smul_smul, ← Finset.smul_sum]
      _ = (-(x (Fin.last n))⁻¹) • (-(x (Fin.last n) • Pi.single i (1 : F))) := by
          rw [hsum_R, hsum_univ]
      _ = (x (Fin.last n))⁻¹ • (x (Fin.last n) • Pi.single i (1 : F)) := by
          rw [neg_smul, smul_neg, neg_neg]
      _ = Pi.single i (1 : F) := inv_smul_smul₀ hx_last _

end ExtendedGeneratorMatrix

/-! ### Structural dual support-weight parameters `Γ_i, γ_i, δ_i^1, δ_i^2, ω_i` -/

section ExtendedParameters

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n : ℕ}

/-- The set `Γ_i` of Hamming weights of codewords `x ∈ C_i^⊥` with `x (Fin.last n) ≠ 0`. -/
noncomputable def dualExtendedSupportWeights (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    Finset ℕ :=
  let _ := Classical.decPred (fun x : Fin (n + 1) → F ↦
    x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual ∧ x (Fin.last n) ≠ 0)
  (Finset.univ.filter fun x : Fin (n + 1) → F ↦
    x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual ∧ x (Fin.last n) ≠ 0).image hammingNorm

/-- Definitional unfolding of `dualExtendedSupportWeights`. -/
lemma dualExtendedSupportWeights_def (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    dualExtendedSupportWeights G i =
      let _ := Classical.decPred (fun x : Fin (n + 1) → F ↦
        x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual ∧ x (Fin.last n) ≠ 0)
      (Finset.univ.filter fun x : Fin (n + 1) → F ↦
        x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual ∧ x (Fin.last n) ≠ 0).image
        hammingNorm := rfl

/-- Membership characterization of `dualExtendedSupportWeights`. -/
@[simp, grind =] lemma mem_dualExtendedSupportWeights_iff {G : Matrix (Fin k) (Fin n) F}
    {i : Fin k} {w : ℕ} :
    w ∈ dualExtendedSupportWeights G i ↔
      ∃ x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual,
        x (Fin.last n) ≠ 0 ∧ hammingNorm x = w := by
  classical
  simp [dualExtendedSupportWeights_def, and_assoc]

/-- The parameter `γ_i := |Γ_i|`. -/
noncomputable def gammaParam (G : Matrix (Fin k) (Fin n) F) (i : Fin k) : ℕ :=
  (dualExtendedSupportWeights G i).card

/-- Definitional unfolding of `gammaParam`. -/
lemma gammaParam_def (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    gammaParam G i = (dualExtendedSupportWeights G i).card := rfl

/-- The parameter `δ_i^1 := min Γ_i`. -/
noncomputable def deltaOneParam (G : Matrix (Fin k) (Fin n) F) (i : Fin k) : ℕ :=
  sInf (dualExtendedSupportWeights G i : Set ℕ)

/-- Definitional unfolding of `deltaOneParam`. -/
lemma deltaOneParam_def (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    deltaOneParam G i = sInf (dualExtendedSupportWeights G i : Set ℕ) := rfl

/-- The parameter `δ_i^2 := min {w ∈ Γ_i | w > δ_i^1}`, defaulting to `δ_i^1` when `γ_i ≤ 1`. -/
noncomputable def deltaTwoParam (G : Matrix (Fin k) (Fin n) F) (i : Fin k) : ℕ :=
  let S := (dualExtendedSupportWeights G i).filter (fun w ↦ deltaOneParam G i < w)
  if S.Nonempty then sInf (S : Set ℕ) else deltaOneParam G i

/-- Definitional unfolding of `deltaTwoParam`. -/
lemma deltaTwoParam_def (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    deltaTwoParam G i =
      let S := (dualExtendedSupportWeights G i).filter (fun w ↦ deltaOneParam G i < w)
      if S.Nonempty then sInf (S : Set ℕ) else deltaOneParam G i := rfl

/-- The multiplicity parameter `ω_i := |{x ∈ C_i^⊥ | x_{n+1} ≠ 0 ∧ wt(x) = δ_i^1}| / (q - 1)`. -/
noncomputable def omegaParam (G : Matrix (Fin k) (Fin n) F) (i : Fin k) : ℕ :=
  let _ := Classical.decPred (fun x : Fin (n + 1) → F ↦
    x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual ∧
      x (Fin.last n) ≠ 0 ∧ hammingNorm x = deltaOneParam G i)
  (Finset.univ.filter fun x : Fin (n + 1) → F ↦
    x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual ∧
      x (Fin.last n) ≠ 0 ∧ hammingNorm x = deltaOneParam G i).card /
    (Fintype.card F - 1)

/-- Definitional unfolding of `omegaParam`. -/
lemma omegaParam_def (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    omegaParam G i =
      let _ := Classical.decPred (fun x : Fin (n + 1) → F ↦
        x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual ∧
          x (Fin.last n) ≠ 0 ∧ hammingNorm x = deltaOneParam G i)
      (Finset.univ.filter fun x : Fin (n + 1) → F ↦
        x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual ∧
          x (Fin.last n) ≠ 0 ∧ hammingNorm x = deltaOneParam G i).card /
        (Fintype.card F - 1) := rfl

/-- Always `δ_i^1 ≤ δ_i^2`. -/
theorem deltaOneParam_le_deltaTwoParam (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    deltaOneParam G i ≤ deltaTwoParam G i := by
  rw [deltaTwoParam_def]
  dsimp only
  split_ifs with hS
  · obtain ⟨w, hw⟩ := hS
    have hw_mem : sInf (((dualExtendedSupportWeights G i).filter
        (fun w ↦ deltaOneParam G i < w) : Finset ℕ) : Set ℕ) ∈
        (((dualExtendedSupportWeights G i).filter
          (fun w ↦ deltaOneParam G i < w) : Finset ℕ) : Set ℕ) :=
      Nat.sInf_mem (Finset.coe_nonempty.mpr ⟨w, hw⟩)
    rw [Finset.mem_coe, Finset.mem_filter] at hw_mem
    exact hw_mem.2.le
  · exact le_rfl

/-- Any recovery set `R` for `i` witnesses nonemptiness of `dualExtendedSupportWeights G i` and
satisfies `δ_i^1 ≤ |R| + 1`. -/
theorem deltaOneParam_le_card_add_one_of_isRecoverySet {G : Matrix (Fin k) (Fin n) F}
    {i : Fin k} {R : Finset (Fin n)} (hR : TauCeti.IsRecoverySet G i R) :
    deltaOneParam G i ≤ R.card + 1 := by
  classical
  obtain ⟨x, hx_dual, hx_supp, hx_last⟩ :=
    (isRecoverySet_iff_exists_extended_dual G i R).mp hR
  have hw_mem : hammingNorm x ∈ dualExtendedSupportWeights G i :=
    mem_dualExtendedSupportWeights_iff.mpr ⟨x, hx_dual, hx_last, rfl⟩
  have hd_le : deltaOneParam G i ≤ hammingNorm x := Nat.sInf_le hw_mem
  have hwt_le : hammingNorm x ≤ R.card + 1 := by
    rw [hammingNorm_eq_ncard_support]
    have hnc :
        (Function.support x).ncard ≤
          (insert (Fin.last n) (Fin.castSucc '' (R : Set (Fin n)))).ncard :=
      Set.ncard_le_ncard hx_supp
    have himg :
        (insert (Fin.last n) (Fin.castSucc '' (R : Set (Fin n)))) =
          ((insert (Fin.last n) (R.image Fin.castSucc) : Finset (Fin (n + 1))) :
            Set (Fin (n + 1))) := by
      ext u; simp
    rw [himg, Set.ncard_coe_finset, Finset.card_insert_of_notMem,
      Finset.card_image_of_injective _ (Fin.castSucc_injective n)] at hnc
    · omega
    · simp
  exact hd_le.trans hwt_le

/-- **Recovery-set cardinality lower bound.** For any `R ∈ R_i^{all}`, `|R| ≥ δ_i^1 - 1`. -/
theorem deltaOneParam_sub_one_le_card_of_isRecoverySet {G : Matrix (Fin k) (Fin n) F}
    {i : Fin k} {R : Finset (Fin n)} (hR : TauCeti.IsRecoverySet G i R) :
    deltaOneParam G i - 1 ≤ R.card := by
  have h := deltaOneParam_le_card_add_one_of_isRecoverySet hR
  omega

/-- Every element `w ∈ Γ_i` satisfies `w ≥ 1` and `δ_i^1 ≤ w`. -/
theorem deltaOneParam_le_of_mem_weights {G : Matrix (Fin k) (Fin n) F}
    {i : Fin k} {w : ℕ} (hw : w ∈ dualExtendedSupportWeights G i) :
    deltaOneParam G i ≤ w :=
  Nat.sInf_le hw

omit [Fintype F] in
private lemma hammingNorm_smul_ne_zero {ι : Type*} [Fintype ι]
    {c : F} (hc : c ≠ 0) (x : ι → F) :
    hammingNorm (c • x) = hammingNorm x := by
  rw [hammingNorm_eq_ncard_support, hammingNorm_eq_ncard_support]
  congr 1
  ext u
  simp [hc]

private lemma one_le_deltaOneParam_of_exists {G : Matrix (Fin k) (Fin n) F} {i : Fin k}
    (hex : ∃ x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual, x (Fin.last n) ≠ 0) :
    1 ≤ deltaOneParam G i := by
  obtain ⟨x, hx_dual, hx_last⟩ := hex
  have hne : (dualExtendedSupportWeights G i : Set ℕ).Nonempty :=
    ⟨hammingNorm x, mem_dualExtendedSupportWeights_iff.mpr ⟨x, hx_dual, hx_last, rfl⟩⟩
  have hmem := Nat.sInf_mem hne
  rw [Finset.mem_coe, mem_dualExtendedSupportWeights_iff] at hmem
  obtain ⟨y, _, hy_last, hy_wt⟩ := hmem
  rw [deltaOneParam_def, ← hy_wt, hammingNorm_eq_ncard_support]
  have hsub : ({Fin.last n} : Set (Fin (n + 1))) ⊆ Function.support y :=
    Set.singleton_subset_iff.mpr (Function.mem_support.mpr hy_last)
  have h1 := Set.ncard_le_ncard hsub
  simpa using h1

theorem deltaTwoParam_le_of_mem_weights_of_gt {G : Matrix (Fin k) (Fin n) F}
    {i : Fin k} {w : ℕ} (hw : w ∈ dualExtendedSupportWeights G i)
    (hgt : deltaOneParam G i < w) :
    deltaTwoParam G i ≤ w := by
  rw [deltaTwoParam_def]
  dsimp only
  have hwS : w ∈ (dualExtendedSupportWeights G i).filter (fun w' ↦ deltaOneParam G i < w') :=
    Finset.mem_filter.mpr ⟨hw, hgt⟩
  split_ifs with h
  · exact Nat.sInf_le hwS
  · exact False.elim (h ⟨w, hwS⟩)

private noncomputable def monicMinDualFinset (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    Finset (Fin (n + 1) → F) :=
  let _ := Classical.decPred (fun x : Fin (n + 1) → F ↦
    x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual ∧
      x (Fin.last n) = 1 ∧ hammingNorm x = deltaOneParam G i)
  Finset.univ.filter fun x : Fin (n + 1) → F ↦
    x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual ∧
      x (Fin.last n) = 1 ∧ hammingNorm x = deltaOneParam G i

private lemma mem_monicMinDualFinset_iff {G : Matrix (Fin k) (Fin n) F} {i : Fin k}
    {x : Fin (n + 1) → F} :
    x ∈ monicMinDualFinset G i ↔
      x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual ∧
        x (Fin.last n) = 1 ∧ hammingNorm x = deltaOneParam G i := by
  classical
  simp [monicMinDualFinset]

private lemma omegaParam_eq_card_monicMinDualFinset (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    omegaParam G i = (monicMinDualFinset G i).card := by
  classical
  let AllMin := Finset.univ.filter fun x : Fin (n + 1) → F ↦
    x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual ∧
      x (Fin.last n) ≠ 0 ∧ hammingNorm x = deltaOneParam G i
  let UnitsF := Finset.univ.filter fun c : F ↦ c ≠ 0
  have hunits : UnitsF.card = Fintype.card F - 1 := by
    have hcomp : UnitsF = Finset.univ.erase (0 : F) := by
      ext c; simp [UnitsF]
    rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hq : 0 < Fintype.card F - 1 := by
    have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    omega
  have hbij : AllMin.card = (UnitsF ×ˢ monicMinDualFinset G i).card := by
    refine Finset.card_bij
      (fun x _ ↦ (x (Fin.last n), (x (Fin.last n))⁻¹ • x))
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun p hp ↦ ?_)
    · simp only [AllMin, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_product, mem_monicMinDualFinset_iff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.1⟩, ?_, ?_, ?_⟩
      · exact Submodule.smul_mem _ _ hx.1
      · simp [inv_mul_cancel₀ hx.2.1]
      · dsimp only
        rw [hammingNorm_smul_ne_zero (inv_ne_zero hx.2.1) x, hx.2.2]
    · have hc : x₁ (Fin.last n) = x₂ (Fin.last n) := congrArg Prod.fst h
      have hy : (x₁ (Fin.last n))⁻¹ • x₁ = (x₂ (Fin.last n))⁻¹ • x₂ := congrArg Prod.snd h
      simp only [AllMin, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      calc x₁ = x₁ (Fin.last n) • ((x₁ (Fin.last n))⁻¹ • x₁) :=
            (smul_inv_smul₀ hx₁.2.1 x₁).symm
        _ = x₂ (Fin.last n) • ((x₂ (Fin.last n))⁻¹ • x₂) := by rw [hy, hc]
        _ = x₂ := smul_inv_smul₀ hx₂.2.1 x₂
    · rw [Finset.mem_product, mem_monicMinDualFinset_iff] at hp
      have hc0 : p.1 ≠ 0 := (Finset.mem_filter.mp hp.1).2
      refine ⟨p.1 • p.2, ?_, ?_⟩
      · simp only [AllMin, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Submodule.smul_mem _ _ hp.2.1, ?_, ?_⟩
        · simp [hc0, hp.2.2.1]
        · rw [hammingNorm_smul_ne_zero hc0 p.2, hp.2.2.2]
      · ext1
        · simp [hp.2.2.1]
        · dsimp only
          rw [Pi.smul_apply, smul_eq_mul, hp.2.2.1, mul_one, inv_smul_smul₀ hc0]
  rw [omegaParam_def]
  have h1 : AllMin.card / (Fintype.card F - 1) = (monicMinDualFinset G i).card := by
    rw [hbij, Finset.card_product, hunits, Nat.mul_div_cancel_left _ hq]
  convert h1 using 3
  ext x
  simp [AllMin]

/-- **Count of minimum-cardinality recovery sets.**
The number of recovery sets `R ∈ R_i^{all}` of cardinality `δ_i^1 - 1` equals `ω_i`. -/
theorem omegaParam_eq_card_minWeightRecoverySets (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    omegaParam G i =
      ((allRecoverySetFinset G i).filter fun R ↦ R.card = deltaOneParam G i - 1).card := by
  classical
  rw [omegaParam_eq_card_monicMinDualFinset]
  let suppBase : (Fin (n + 1) → F) → Finset (Fin n) := fun x ↦
    Finset.univ.filter fun j : Fin n ↦ x (Fin.castSucc j) ≠ 0
  have hsuppBase_card : ∀ {x : Fin (n + 1) → F}, x (Fin.last n) ≠ 0 →
      (suppBase x).card + 1 = hammingNorm x := by
    intro x hx_last
    rw [hammingNorm_eq_ncard_support]
    have hset :
        Function.support x =
          ((insert (Fin.last n) ((suppBase x).image Fin.castSucc) : Finset (Fin (n + 1))) :
            Set (Fin (n + 1))) := by
      ext u
      refine Fin.lastCases ?_ ?_ u
      · simp [hx_last]
      · intro j
        simp [suppBase]
    rw [hset, Set.ncard_coe_finset, Finset.card_insert_of_notMem,
      Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
    simp
  refine Finset.card_bij
    (fun x _ ↦ suppBase x)
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun R hR ↦ ?_)
  · rw [mem_monicMinDualFinset_iff] at hx
    rw [Finset.mem_filter, mem_allRecoverySetFinset_iff]
    have hx_last : x (Fin.last n) ≠ 0 := by simp [hx.2.1]
    have hcard : (suppBase x).card + 1 = deltaOneParam G i :=
      (hsuppBase_card hx_last).trans hx.2.2
    refine ⟨(isRecoverySet_iff_exists_extended_dual G i (suppBase x)).mpr
      ⟨x, hx.1, ?_, hx_last⟩, by omega⟩
    intro u hu
    rw [Function.mem_support] at hu
    refine Fin.lastCases (fun _ ↦ Set.mem_insert _ _) (fun j hj ↦ ?_) u hu
    exact Set.mem_insert_of_mem _ (Set.mem_image_of_mem _
      (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)))
  · rw [mem_monicMinDualFinset_iff] at hx₁ hx₂
    by_contra hne
    have hex_j : ∃ j : Fin n, x₁ (Fin.castSucc j) ≠ x₂ (Fin.castSucc j) := by
      by_contra hall
      push Not at hall
      apply hne
      ext u
      refine Fin.lastCases ?_ hall u
      rw [hx₁.2.1, hx₂.2.1]
    obtain ⟨j₀, hj₀⟩ := hex_j
    have hj₀_mem : j₀ ∈ suppBase x₁ := by
      by_contra hnot
      have h1 : x₁ (Fin.castSucc j₀) = 0 := by
        simpa [suppBase] using hnot
      have h2 : x₂ (Fin.castSucc j₀) = 0 := by
        have hnot2 : j₀ ∉ suppBase x₂ := h ▸ hnot
        simpa [suppBase] using hnot2
      exact hj₀ (h1.trans h2.symm)
    have hy₂_ne : x₂ (Fin.castSucc j₀) ≠ 0 := by
      have hj₀_mem2 : j₀ ∈ suppBase x₂ := h ▸ hj₀_mem
      exact (Finset.mem_filter.mp hj₀_mem2).2
    let c : F := x₁ (Fin.castSucc j₀) / x₂ (Fin.castSucc j₀)
    have hc_ne_one : c ≠ 1 := by
      intro hc1
      exact hj₀ ((div_eq_one_iff_eq hy₂_ne).mp hc1)
    let z : Fin (n + 1) → F := x₁ - c • x₂
    have hz_dual : z ∈ (extendedGenMatrix G i).generatedBy.euclideanDual :=
      Submodule.sub_mem _ hx₁.1 (Submodule.smul_mem _ c hx₂.1)
    have hz_last : z (Fin.last n) ≠ 0 := by
      simp [z, hx₁.2.1, hx₂.2.1, sub_eq_zero, Ne.symm hc_ne_one]
    have hz_j₀ : z (Fin.castSucc j₀) = 0 := by
      simp [z, c, div_mul_cancel₀ _ hy₂_ne]
    have hz_supp :
        Function.support z ⊆ Function.support x₁ \ {Fin.castSucc j₀} := by
      intro u hu
      rw [Function.mem_support] at hu
      rw [Set.mem_sdiff, Set.mem_singleton_iff, Function.mem_support]
      refine ⟨fun hx₁u ↦ ?_, fun hu_eq ↦ hu (hu_eq ▸ hz_j₀)⟩
      revert hu
      refine Fin.lastCases (fun hlast _ ↦ ?_) (fun j hj hu ↦ ?_) u hx₁u
      · have h1 := hx₁.2.1
        rw [hlast] at h1
        exact one_ne_zero h1.symm
      · have hj_not1 : j ∉ suppBase x₁ := by simp [suppBase, hj]
        have hj_not2 : j ∉ suppBase x₂ := h ▸ hj_not1
        have hx₂j : x₂ (Fin.castSucc j) = 0 := by simpa [suppBase] using hj_not2
        simp [z, hj, hx₂j] at hu
    have hz_wt_lt : hammingNorm z < deltaOneParam G i := by
      rw [hammingNorm_eq_ncard_support]
      have hnc : (Function.support z).ncard ≤ (Function.support x₁ \ {Fin.castSucc j₀}).ncard :=
        Set.ncard_le_ncard hz_supp
      have hj₀_supp : Fin.castSucc j₀ ∈ Function.support x₁ :=
        Function.mem_support.mpr (Finset.mem_filter.mp hj₀_mem).2
      rw [Set.ncard_sdiff_singleton_of_mem hj₀_supp, ← hammingNorm_eq_ncard_support x₁,
        hx₁.2.2] at hnc
      have hd_pos : 1 ≤ deltaOneParam G i :=
        one_le_deltaOneParam_of_exists ⟨x₁, hx₁.1, by simp [hx₁.2.1]⟩
      omega
    have hd_le_z : deltaOneParam G i ≤ hammingNorm z :=
      Nat.sInf_le (mem_dualExtendedSupportWeights_iff.mpr ⟨z, hz_dual, hz_last, rfl⟩)
    omega
  · rw [Finset.mem_filter, mem_allRecoverySetFinset_iff] at hR
    obtain ⟨x, hx_dual, hx_supp, hx_last⟩ :=
      (isRecoverySet_iff_exists_extended_dual G i R).mp hR.1
    let y : Fin (n + 1) → F := (x (Fin.last n))⁻¹ • x
    have hy_dual : y ∈ (extendedGenMatrix G i).generatedBy.euclideanDual :=
      Submodule.smul_mem _ _ hx_dual
    have hy_last : y (Fin.last n) = 1 := by simp [y, inv_mul_cancel₀ hx_last]
    have hy_supp :
        Function.support y ⊆ insert (Fin.last n) (Fin.castSucc '' (R : Set (Fin n))) := by
      intro u hu
      apply hx_supp
      rw [Function.mem_support] at hu ⊢
      intro hxu
      simp [y, hxu] at hu
    have hy_wt_ge : deltaOneParam G i ≤ hammingNorm y :=
      Nat.sInf_le (mem_dualExtendedSupportWeights_iff.mpr ⟨y, hy_dual, by simp [hy_last], rfl⟩)
    have hy_wt_le : hammingNorm y ≤ deltaOneParam G i := by
      rw [hammingNorm_eq_ncard_support]
      have hnc :
          (Function.support y).ncard ≤
            (insert (Fin.last n) (Fin.castSucc '' (R : Set (Fin n)))).ncard :=
        Set.ncard_le_ncard hy_supp
      have himg :
          (insert (Fin.last n) (Fin.castSucc '' (R : Set (Fin n)))) =
            ((insert (Fin.last n) (R.image Fin.castSucc) : Finset (Fin (n + 1))) :
              Set (Fin (n + 1))) := by
        ext u; simp
      rw [himg, Set.ncard_coe_finset, Finset.card_insert_of_notMem,
        Finset.card_image_of_injective _ (Fin.castSucc_injective n), hR.2] at hnc
      · have hy_ge := hy_wt_ge
        rw [hammingNorm_eq_ncard_support] at hy_ge
        have hy1 : 1 ≤ deltaOneParam G i :=
          one_le_deltaOneParam_of_exists ⟨y, hy_dual, by simp [hy_last]⟩
        omega
      · simp
    have hy_wt : hammingNorm y = deltaOneParam G i := le_antisymm hy_wt_le hy_wt_ge
    refine ⟨y, mem_monicMinDualFinset_iff.mpr ⟨hy_dual, hy_last, hy_wt⟩, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      have hj_ne : y (Fin.castSucc j) ≠ 0 := (Finset.mem_filter.mp hj).2
      have hmem := hy_supp (Function.mem_support.mpr hj_ne)
      simp only [Set.mem_insert_iff, Fin.castSucc_ne_last, Set.mem_image, Finset.mem_coe,
        Fin.castSucc_inj, exists_eq_right, false_or] at hmem
      exact hmem
    · have hcard_y : (suppBase y).card + 1 = deltaOneParam G i :=
        (hsuppBase_card (by simp [hy_last])).trans hy_wt
      omega

end ExtendedParameters

/-! ### Second Dual Distance Bound and systematic `d^⊥ ≥ 3` specialization -/

section SecondDualDistanceBound

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n : ℕ}

/-- Every minimal recovery set `S ∈ R_i^{min}` with `|S| ≠ δ_i^1 - 1` has cardinality at least
`δ_i^2 - 1`. -/
theorem deltaTwoParam_sub_one_le_card_of_isMinimalRecoverySet {G : Matrix (Fin k) (Fin n) F}
    {i : Fin k} {S : Finset (Fin n)} (hmin : TauCeti.IsMinimalRecoverySet G i S)
    (hne : S.card ≠ deltaOneParam G i - 1) :
    deltaTwoParam G i - 1 ≤ S.card := by
  classical
  obtain ⟨x, hx_dual, hx_supp, hx_last⟩ :=
    (isRecoverySet_iff_exists_extended_dual G i S).mp hmin.1
  have hw_mem : hammingNorm x ∈ dualExtendedSupportWeights G i :=
    mem_dualExtendedSupportWeights_iff.mpr ⟨x, hx_dual, hx_last, rfl⟩
  have hw_pos : 1 ≤ hammingNorm x := by
    rw [hammingNorm_eq_ncard_support]
    have hsub : ({Fin.last n} : Set (Fin (n + 1))) ⊆ Function.support x :=
      Set.singleton_subset_iff.mpr (Function.mem_support.mpr hx_last)
    have h1 := Set.ncard_le_ncard hsub
    simpa using h1
  have hd1_le_w : deltaOneParam G i ≤ hammingNorm x := deltaOneParam_le_of_mem_weights hw_mem
  have hd1_le_card : deltaOneParam G i - 1 ≤ S.card :=
    deltaOneParam_sub_one_le_card_of_isRecoverySet hmin.1
  have hw_ne_d1 : hammingNorm x ≠ deltaOneParam G i := by
    intro hweq
    let R' : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ x (Fin.castSucc j) ≠ 0
    have hR'_sub : R' ⊆ S := by
      intro j hj
      have hj_ne : x (Fin.castSucc j) ≠ 0 := (Finset.mem_filter.mp hj).2
      have hmem := hx_supp (Function.mem_support.mpr hj_ne)
      simp only [Set.mem_insert_iff, Fin.castSucc_ne_last, Set.mem_image, Finset.mem_coe,
        Fin.castSucc_inj, exists_eq_right, false_or] at hmem
      exact hmem
    have hR'_rec : TauCeti.IsRecoverySet G i R' := by
      refine (isRecoverySet_iff_exists_extended_dual G i R').mpr ⟨x, hx_dual, ?_, hx_last⟩
      intro u hu
      rw [Function.mem_support] at hu
      refine Fin.lastCases (fun _ ↦ Set.mem_insert _ _) (fun j hj ↦ ?_) u hu
      exact Set.mem_insert_of_mem _ (Set.mem_image_of_mem _
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)))
    have hR'_eq : R' = S := by
      by_contra hR'_ne
      exact hmin.2 R' (ssubset_iff_subset_ne.mpr ⟨hR'_sub, hR'_ne⟩) hR'_rec
    have hsupp_eq :
        Function.support x =
          ((insert (Fin.last n) (R'.image Fin.castSucc) : Finset (Fin (n + 1))) :
            Set (Fin (n + 1))) := by
      ext u
      refine Fin.lastCases (by simp [hx_last]) (fun j ↦ by simp [R']) u
    have hcard_R' : R'.card + 1 = hammingNorm x := by
      rw [hammingNorm_eq_ncard_support, hsupp_eq, Set.ncard_coe_finset,
        Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
    rw [hR'_eq, hweq] at hcard_R'
    omega
  have hw_gt : deltaOneParam G i < hammingNorm x := by omega
  have hd2_le_w : deltaTwoParam G i ≤ hammingNorm x :=
    deltaTwoParam_le_of_mem_weights_of_gt hw_mem hw_gt
  have hw_le_card : hammingNorm x ≤ S.card + 1 := by
    rw [hammingNorm_eq_ncard_support]
    have hnc :
        (Function.support x).ncard ≤
          (insert (Fin.last n) (Fin.castSucc '' (S : Set (Fin n)))).ncard :=
      Set.ncard_le_ncard hx_supp
    have himg :
        (insert (Fin.last n) (Fin.castSucc '' (S : Set (Fin n)))) =
          ((insert (Fin.last n) (S.image Fin.castSucc) : Finset (Fin (n + 1))) :
            Set (Fin (n + 1))) := by
      ext u; simp
    rw [himg, Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Fin.castSucc_injective n)] at hnc
    omega
  omega

end SecondDualDistanceBound

section RankOfRecoverySystem

variable {F : Type*} [Field F] {k n : ℕ}

/-- A matrix `G` that admits a recovery `G`-system has full row rank `k`. -/
theorem rank_eq_of_recoverySystem {G : Matrix (Fin k) (Fin n) F} (R : RecoverySystem G) :
    G.rank = Fintype.card (Fin k) := by
  have hgt_top : Gᵀ.generatedBy = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_sum : v = ∑ i : Fin k, v i • Pi.single i (1 : F) := by
      ext r
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    rw [hv_sum]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) ?_
    obtain ⟨S, hS⟩ := R.nonempty i
    have hrec := (TauCeti.isRecoverySet_iff.mp (R.isRecoverySet i S hS))
    have hspan_le :
        Submodule.span F (G.col '' (S : Set (Fin n))) ≤ Gᵀ.generatedBy := by
      rw [Matrix.generatedBy_eq_span_rows]
      refine Submodule.span_mono ?_
      rintro _ ⟨j, _, rfl⟩
      exact ⟨j, rfl⟩
    exact hspan_le hrec
  have hfinrank := congrArg (fun M : TauCeti.LinearCode F (Fin k) ↦ Module.finrank F M) hgt_top
  rw [Matrix.finrank_generatedBy, Matrix.rank_transpose, finrank_top,
    Module.finrank_fintype_fun_eq_card] at hfinrank
  exact hfinrank

end RankOfRecoverySystem

section SecondDualDistanceBound

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n : ℕ}

/-- **Second Dual Distance Bound.** For any `G : Matrix (Fin k) (Fin n) F`, any recovery
`G`-system `R`, and any `λ ∈ Λ(R, 1)`, writing `ℓ_i = min λ_i 1`,
`∑ i, ((δ_i^2 - 1)(λ_i - ω_i * ℓ_i) + (δ_i^1 - 1) * ω_i * ℓ_i) ≤ n`. -/
theorem second_dual_distance_bound {G : Matrix (Fin k) (Fin n) F}
    {R : RecoverySystem G} {lam : Fin k → ℝ}
    (hlam : lam ∈ serviceRateRegionOfSystem R 1) :
    ∑ i : Fin k,
      (((deltaTwoParam G i : ℝ) - 1) * (lam i - (omegaParam G i : ℝ) * min (lam i) 1) +
        ((deltaOneParam G i : ℝ) - 1) * ((omegaParam G i : ℝ) * min (lam i) 1)) ≤
      (n : ℝ) := by
  classical
  have hrk : G.rank = Fintype.card (Fin k) := rank_eq_of_recoverySystem R
  have hlam_min : lam ∈ serviceRateRegionOfSystem (minRecoverySystem G hrk) 1 := by
    rw [serviceRateRegionOfSystem_minRecoverySystem_eq_all]
    exact serviceRateRegionOfSystem_mono (isSubSystem_allRecoverySystem hrk R) 1 hlam
  obtain ⟨alloc, rfl⟩ := hlam_min
  let Rmin := minRecoverySystem G hrk
  have hterm : ∀ i : Fin k,
      ((deltaTwoParam G i : ℝ) - 1) *
          (alloc.demand i - (omegaParam G i : ℝ) * min (alloc.demand i) 1) +
        ((deltaOneParam G i : ℝ) - 1) * ((omegaParam G i : ℝ) * min (alloc.demand i) 1) ≤
        ∑ S : {S : Finset (Fin n) // S ∈ Rmin.sets i}, (S.1.card : ℝ) * alloc.rate i S := by
    intro i
    let m : ℝ :=
      ∑ S : {S : Finset (Fin n) // S ∈ Rmin.sets i},
        if S.1.card = deltaOneParam G i - 1 then alloc.rate i S else 0
    have hm_le : m ≤ (omegaParam G i : ℝ) * min (alloc.demand i) 1 := by
      have hcard_le :
          ((Rmin.sets i).filter fun S ↦ S.card = deltaOneParam G i - 1).card ≤ omegaParam G i := by
        rw [omegaParam_eq_card_minWeightRecoverySets]
        refine Finset.card_le_card fun S hS ↦ ?_
        rw [Finset.mem_filter] at hS ⊢
        exact ⟨mem_allRecoverySetFinset_iff.mpr (Rmin.isRecoverySet i S hS.1), hS.2⟩
      have hm_eq :
          m = ∑ S ∈ (Rmin.sets i).filter (fun S ↦ S.card = deltaOneParam G i - 1),
            if h : S ∈ Rmin.sets i then alloc.rate i ⟨S, h⟩ else 0 := by
        dsimp only [m]
        rw [Finset.sum_filter, ← Finset.sum_coe_sort (Rmin.sets i) (fun S ↦
            if S.card = deltaOneParam G i - 1 then
              (if h : S ∈ Rmin.sets i then alloc.rate i ⟨S, h⟩ else 0) else 0)]
        congr 1
        ext S
        split_ifs with hcard hmem
        · rfl
        · exact False.elim (hmem S.2)
        · rfl
      rw [hm_eq]
      calc ∑ S ∈ (Rmin.sets i).filter (fun S ↦ S.card = deltaOneParam G i - 1),
            (if h : S ∈ Rmin.sets i then alloc.rate i ⟨S, h⟩ else 0)
          ≤ ∑ _S ∈ (Rmin.sets i).filter (fun S ↦ S.card = deltaOneParam G i - 1),
              min (alloc.demand i) 1 := by
            refine Finset.sum_le_sum fun S hS ↦ ?_
            have hS' : S ∈ Rmin.sets i := (Finset.mem_filter.mp hS).1
            split_ifs
            exact alloc.rate_le_min_demand_cap i ⟨S, hS'⟩
        _ = (((Rmin.sets i).filter (fun S ↦ S.card = deltaOneParam G i - 1)).card : ℝ) *
              min (alloc.demand i) 1 := by simp
        _ ≤ (omegaParam G i : ℝ) * min (alloc.demand i) 1 := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) ?_
            exact le_min (alloc.demand_nonneg i) zero_le_one
    have hsplit :
        (∑ S : {S : Finset (Fin n) // S ∈ Rmin.sets i}, (S.1.card : ℝ) * alloc.rate i S) =
          (∑ S : {S : Finset (Fin n) // S ∈ Rmin.sets i},
            if S.1.card = deltaOneParam G i - 1 then (S.1.card : ℝ) * alloc.rate i S else 0) +
          (∑ S : {S : Finset (Fin n) // S ∈ Rmin.sets i},
            if S.1.card ≠ deltaOneParam G i - 1 then (S.1.card : ℝ) * alloc.rate i S else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      split_ifs <;> first | contradiction | ring
    have hpart1 :
        ((deltaOneParam G i : ℝ) - 1) * m ≤
          ∑ S : {S : Finset (Fin n) // S ∈ Rmin.sets i},
            if S.1.card = deltaOneParam G i - 1 then (S.1.card : ℝ) * alloc.rate i S else 0 := by
      dsimp only [m]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      split_ifs with hcard
      · have hd1 : 1 ≤ deltaOneParam G i :=
          one_le_deltaOneParam_of_exists
            (let ⟨x, hx_dual, _, hx_last⟩ :=
              (isRecoverySet_iff_exists_extended_dual G i S.1).mp (Rmin.isRecoverySet i S.1 S.2)
             ⟨x, hx_dual, hx_last⟩)
        have hScast : (S.1.card : ℝ) = (deltaOneParam G i : ℝ) - 1 := by
          have h1 : ((S.1.card : ℕ) : ℝ) = ((deltaOneParam G i - 1 : ℕ) : ℝ) := by
            exact_mod_cast hcard
          rwa [Nat.cast_sub hd1, Nat.cast_one] at h1
        rw [hScast]
      · simp
    have hpart2 :
        ((deltaTwoParam G i : ℝ) - 1) * (alloc.demand i - m) ≤
          ∑ S : {S : Finset (Fin n) // S ∈ Rmin.sets i},
            if S.1.card ≠ deltaOneParam G i - 1 then (S.1.card : ℝ) * alloc.rate i S else 0 := by
      have hdiff :
          alloc.demand i - m =
            ∑ S : {S : Finset (Fin n) // S ∈ Rmin.sets i},
              if S.1.card ≠ deltaOneParam G i - 1 then alloc.rate i S else 0 := by
        rw [FeasibleAllocation.demand_def]
        dsimp only [m]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        split_ifs <;> first | contradiction | ring
      rw [hdiff, Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      split_ifs with hcard
      · have hminS : TauCeti.IsMinimalRecoverySet G i S.1 :=
          (mem_minRecoverySetFinset_iff.mp S.2)
        have hd2_nat : deltaTwoParam G i - 1 ≤ S.1.card :=
          deltaTwoParam_sub_one_le_card_of_isMinimalRecoverySet hminS hcard
        have hd1_pos : 1 ≤ deltaOneParam G i :=
          one_le_deltaOneParam_of_exists
            (let ⟨x, hx_dual, _, hx_last⟩ :=
              (isRecoverySet_iff_exists_extended_dual G i S.1).mp hminS.1
             ⟨x, hx_dual, hx_last⟩)
        have hd2_pos : 1 ≤ deltaTwoParam G i := hd1_pos.trans (deltaOneParam_le_deltaTwoParam G i)
        have hd2_le_card : (deltaTwoParam G i : ℝ) - 1 ≤ (S.1.card : ℝ) := by
          have hcast : ((deltaTwoParam G i - 1 : ℕ) : ℝ) ≤ (S.1.card : ℝ) := by
            exact_mod_cast hd2_nat
          rwa [Nat.cast_sub hd2_pos, Nat.cast_one] at hcast
        exact mul_le_mul_of_nonneg_right hd2_le_card (alloc.nonneg i S)
      · simp
    have hd12 : (deltaOneParam G i : ℝ) ≤ (deltaTwoParam G i : ℝ) := by
      exact_mod_cast deltaOneParam_le_deltaTwoParam G i
    have halg :
        ((deltaTwoParam G i : ℝ) - 1) *
            (alloc.demand i - (omegaParam G i : ℝ) * min (alloc.demand i) 1) +
          ((deltaOneParam G i : ℝ) - 1) * ((omegaParam G i : ℝ) * min (alloc.demand i) 1) ≤
          ((deltaOneParam G i : ℝ) - 1) * m +
            ((deltaTwoParam G i : ℝ) - 1) * (alloc.demand i - m) := by
      nlinarith
    linarith [hsplit, hpart1, hpart2, halg]
  calc ∑ i : Fin k,
        (((deltaTwoParam G i : ℝ) - 1) *
            (alloc.demand i - (omegaParam G i : ℝ) * min (alloc.demand i) 1) +
          ((deltaOneParam G i : ℝ) - 1) * ((omegaParam G i : ℝ) * min (alloc.demand i) 1))
      ≤ ∑ i : Fin k, ∑ S : {S : Finset (Fin n) // S ∈ Rmin.sets i},
          (S.1.card : ℝ) * alloc.rate i S := Finset.sum_le_sum fun i _ ↦ hterm i
    _ ≤ (Fintype.card (Fin n) : ℝ) := total_capacity_bound alloc
    _ = (n : ℝ) := by simp

/-- **Parameters of systematic codes with `d^⊥ ≥ 3`.**
If `G` is systematic (`k < n`) and `d^⊥ ≥ 3`, then for every `i : Fin k`,
`δ_i^1 = 2`, `ω_i = 1`, and `δ_i^2 ≥ d^⊥`. -/
theorem systematic_params_of_three_le_dualDistance (hkn : k < n)
    {G : Matrix (Fin k) (Fin n) F} (hsys : IsSystematic hkn.le G)
    (hd : 3 ≤ dualDistance G) (i : Fin k) :
    deltaOneParam G i = 2 ∧ omegaParam G i = 1 ∧ dualDistance G ≤ deltaTwoParam G i := by
  classical
  let i₀ : Fin (n + 1) := Fin.castSucc (Fin.castLE hkn.le i)
  let x₀ : Fin (n + 1) → F :=
    fun u ↦ if u = i₀ then (1 : F) else if u = Fin.last n then (-1 : F) else 0
  have hx₀_dual : x₀ ∈ (extendedGenMatrix G i).generatedBy.euclideanDual := by
    rw [mem_euclideanDual_extendedGenMatrix_iff]
    ext r
    simp only [Pi.zero_apply]
    have hlast_ne : Fin.last n ≠ i₀ := (Fin.castSucc_ne_last _).symm
    have hmul :
        (G *ᵥ (fun j : Fin n ↦ x₀ (Fin.castSucc j))) r = G r (Fin.castLE hkn.le i) := by
      simp only [Matrix.mulVec_apply, dotProduct, x₀, i₀, Fin.castSucc_inj]
      rw [Finset.sum_eq_single (Fin.castLE hkn.le i)]
      · simp
      · intro j _ hj
        simp [hj]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    have hGi : G r (Fin.castLE hkn.le i) = (Pi.single i (1 : F) : Fin k → F) r :=
      congrFun (hsys i) r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmul, hGi, x₀, hlast_ne, ↓reduceIte]
    ring
  have hx₀_last : x₀ (Fin.last n) = -1 := by
    have hi₀_ne_last : i₀ ≠ Fin.last n := Fin.castSucc_ne_last _
    simp [x₀, hi₀_ne_last.symm]
  have hx₀_wt : hammingNorm x₀ = 2 := by
    rw [hammingNorm_eq_ncard_support]
    have hsupp : Function.support x₀ = (({i₀, Fin.last n} : Finset (Fin (n + 1))) :
        Set (Fin (n + 1))) := by
      ext u
      simp only [Function.mem_support, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, x₀]
      split_ifs with h1 h2
      · simp [h1]
      · simp [h2]
      · simp [h1, h2]
    rw [hsupp, Set.ncard_coe_finset, Finset.card_pair (Fin.castSucc_ne_last _)]
  have hx₀_mem : 2 ∈ dualExtendedSupportWeights G i :=
    mem_dualExtendedSupportWeights_iff.mpr ⟨x₀, hx₀_dual, by simp [hx₀_last], hx₀_wt⟩
  have h_no_wt_one : ∀ y ∈ (extendedGenMatrix G i).generatedBy.euclideanDual,
      y (Fin.last n) ≠ 0 → 2 ≤ hammingNorm y := by
    intro y hy_dual hy_last
    by_contra hlt
    have hy_wt_le1 : hammingNorm y ≤ 1 := by omega
    have hy_other0 : ∀ j : Fin n, y (Fin.castSucc j) = 0 := by
      intro j
      by_contra hne
      have hsub :
          (({Fin.castSucc j, Fin.last n} : Finset (Fin (n + 1))) : Set (Fin (n + 1))) ⊆
            Function.support y := by
        intro u hu
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl
        · exact Function.mem_support.mpr hne
        · exact Function.mem_support.mpr hy_last
      have hcard := Set.ncard_le_ncard hsub
      rw [Set.ncard_coe_finset, Finset.card_pair (Fin.castSucc_ne_last _),
        ← hammingNorm_eq_ncard_support] at hcard
      omega
    rw [mem_euclideanDual_extendedGenMatrix_iff] at hy_dual
    have h0 := congrFun hy_dual i
    simp [Matrix.mulVec_apply, dotProduct, hy_other0, hy_last] at h0
  have hd1 : deltaOneParam G i = 2 := by
    apply le_antisymm (Nat.sInf_le hx₀_mem)
    have hmem := Nat.sInf_mem (⟨2, hx₀_mem⟩ : (dualExtendedSupportWeights G i : Set ℕ).Nonempty)
    rw [Finset.mem_coe, mem_dualExtendedSupportWeights_iff] at hmem
    obtain ⟨y, hy_dual, hy_last, hy_wt⟩ := hmem
    rw [← hy_wt]
    exact h_no_wt_one y hy_dual hy_last
  have h_unique_wt2 : ∀ y ∈ (extendedGenMatrix G i).generatedBy.euclideanDual,
      y (Fin.last n) = -1 → hammingNorm y = 2 → y = x₀ := by
    intro y hy_dual hy_last hy_wt
    let z : Fin n → F := fun j ↦ y (Fin.castSucc j) - x₀ (Fin.castSucc j)
    have hz_dual : z ∈ G.generatedBy.euclideanDual := by
      rw [mem_euclideanDual_generatedBy_iff]
      rw [mem_euclideanDual_extendedGenMatrix_iff] at hy_dual hx₀_dual
      ext r
      simp only [Pi.zero_apply]
      have h1 := congrFun hy_dual r
      have h2 := congrFun hx₀_dual r
      simp only [Pi.zero_apply] at h1 h2
      have h1' :
          (∑ j : Fin n, G r j * y (Fin.castSucc j)) +
            y (Fin.last n) * (Pi.single i (1 : F) : Fin k → F) r = 0 := by
        simpa [Matrix.mulVec, dotProduct] using h1
      have h2' :
          (∑ j : Fin n, G r j * x₀ (Fin.castSucc j)) +
            x₀ (Fin.last n) * (Pi.single i (1 : F) : Fin k → F) r = 0 := by
        simpa [Matrix.mulVec, dotProduct] using h2
      rw [hy_last] at h1'
      rw [hx₀_last] at h2'
      have hz_sum : (G *ᵥ z) r =
          (∑ j : Fin n, G r j * y (Fin.castSucc j)) -
            (∑ j : Fin n, G r j * x₀ (Fin.castSucc j)) := by
        simp [Matrix.mulVec, dotProduct, z, mul_sub, Finset.sum_sub_distrib]
      rw [hz_sum]
      linear_combination h1' - h2'
    have hz_wt_le2 : hammingNorm z ≤ 2 := by
      rw [hammingNorm_eq_ncard_support]
      let py : Fin n → F := fun j ↦ y (Fin.castSucc j)
      let px : Fin n → F := fun j ↦ x₀ (Fin.castSucc j)
      have hpy_wt : hammingNorm py = 1 := by
        rw [hammingNorm_eq_ncard_support]
        have hsupp_y :
            Function.support y =
              insert (Fin.last n) (Fin.castSucc '' Function.support py) := by
          ext u
          refine Fin.lastCases (by simp [hy_last]) (fun j ↦ by simp [py]) u
        have hnc := congrArg Set.ncard hsupp_y
        rw [← hammingNorm_eq_ncard_support, hy_wt, Set.ncard_insert_of_notMem (by simp),
          Set.ncard_image_of_injective _ (Fin.castSucc_injective n)] at hnc
        omega
      have hpx_wt : hammingNorm px = 1 := by
        rw [hammingNorm_eq_ncard_support]
        have hsupp_x :
            Function.support x₀ =
              insert (Fin.last n) (Fin.castSucc '' Function.support px) := by
          ext u
          refine Fin.lastCases (by simp [hx₀_last]) (fun j ↦ by simp [px]) u
        have hnc := congrArg Set.ncard hsupp_x
        rw [← hammingNorm_eq_ncard_support, hx₀_wt, Set.ncard_insert_of_notMem (by simp),
          Set.ncard_image_of_injective _ (Fin.castSucc_injective n)] at hnc
        omega
      have hsub : Function.support z ⊆ Function.support py ∪ Function.support px := by
        intro j hj
        rw [Function.mem_support] at hj
        by_contra hnot
        simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
        simp [z, py, px, hnot.1, hnot.2] at hj
      have hnc := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
      rw [← hammingNorm_eq_ncard_support py, ← hammingNorm_eq_ncard_support px,
        hpy_wt, hpx_wt] at hnc
      omega
    have hz0 : z = 0 := by
      by_contra hzne
      have hd_le := Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hz_dual hzne
      rw [← dualDistance_def] at hd_le
      omega
    ext u
    refine Fin.lastCases ?_ (fun j ↦ ?_) u
    · rw [hy_last, hx₀_last]
    · exact sub_eq_zero.mp (congrFun hz0 j)
  have homega : omegaParam G i = 1 := by
    rw [omegaParam_eq_card_monicMinDualFinset, Finset.card_eq_one]
    refine ⟨-x₀, ?_⟩
    ext y
    rw [mem_monicMinDualFinset_iff, Finset.mem_singleton, hd1]
    constructor
    · rintro ⟨hy_dual, hy_last, hy_wt⟩
      have hneg_y : -y = x₀ := by
        refine h_unique_wt2 (-y) (Submodule.neg_mem _ hy_dual) ?_ ?_
        · simp [hy_last]
        · simpa using hy_wt
      exact neg_eq_iff_eq_neg.mp hneg_y
    · rintro rfl
      refine ⟨Submodule.neg_mem _ hx₀_dual, ?_, ?_⟩
      · simp [hx₀_last]
      · simpa using hx₀_wt
  have hd2 : dualDistance G ≤ deltaTwoParam G i := by
    have hdual_ne_bot : G.generatedBy.euclideanDual ≠ ⊥ := by
      intro hbot
      have hdim := Submodule.finrank_add_finrank_euclideanDual G.generatedBy
      rw [hbot, finrank_bot, add_zero, Matrix.finrank_generatedBy, hsys.rank_eq,
        Fintype.card_fin] at hdim
      omega
    obtain ⟨w, hw_dual, hw_ne0, hw_wt⟩ :=
      Set.exists_hammingNorm_eq_hammingMinDist (E := G.generatedBy.euclideanDual.toAddSubgroup)
        (fun h ↦ hdual_ne_bot (Submodule.toAddSubgroup_injective h))
    change w ∈ G.generatedBy.euclideanDual at hw_dual
    change hammingNorm w = dualDistance G at hw_wt
    let yw : Fin (n + 1) → F :=
      Fin.lastCases (-1 : F) (fun j ↦ w j + x₀ (Fin.castSucc j))
    have hyw_dual : yw ∈ (extendedGenMatrix G i).generatedBy.euclideanDual := by
      rw [mem_euclideanDual_extendedGenMatrix_iff]
      rw [mem_euclideanDual_generatedBy_iff] at hw_dual
      rw [mem_euclideanDual_extendedGenMatrix_iff] at hx₀_dual
      ext r
      simp only [Pi.zero_apply]
      have h1 := congrFun hw_dual r
      have h2 := congrFun hx₀_dual r
      simp only [Pi.zero_apply] at h1 h2
      have h1' : (∑ j : Fin n, G r j * w j) = 0 := by
        simpa [Matrix.mulVec, dotProduct] using h1
      have h2' :
          (∑ j : Fin n, G r j * x₀ (Fin.castSucc j)) +
            x₀ (Fin.last n) * (Pi.single i (1 : F) : Fin k → F) r = 0 := by
        simpa [Matrix.mulVec, dotProduct] using h2
      rw [hx₀_last] at h2'
      have hyw_sum :
          ((G *ᵥ fun j : Fin n ↦ yw (Fin.castSucc j)) +
            yw (Fin.last n) • (Pi.single i (1 : F) : Fin k → F)) r =
            (∑ j : Fin n, G r j * w j) +
              ((∑ j : Fin n, G r j * x₀ (Fin.castSucc j)) -
                (Pi.single i (1 : F) : Fin k → F) r) := by
        simp only [Matrix.mulVec, dotProduct, yw, Fin.lastCases_last, Fin.lastCases_castSucc,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        ring
      rw [hyw_sum]
      linear_combination h1' + h2'
    have hyw_last : yw (Fin.last n) = -1 := by simp [yw]
    have hyw_ne_x₀ : yw ≠ x₀ := by
      intro heq
      apply hw_ne0
      ext j
      have hj := congrFun heq (Fin.castSucc j)
      simp only [yw, Fin.lastCases_castSucc, add_eq_right] at hj
      exact hj
    have hyw_wt_gt2 : 2 < hammingNorm yw := by
      have hge2 := h_no_wt_one yw hyw_dual (by simp [hyw_last])
      by_contra hle2
      have heq2 : hammingNorm yw = 2 := by omega
      exact hyw_ne_x₀ (h_unique_wt2 yw hyw_dual hyw_last heq2)
    have hS_ne :
        ((dualExtendedSupportWeights G i).filter (fun m ↦ deltaOneParam G i < m)).Nonempty := by
      refine ⟨hammingNorm yw, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact mem_dualExtendedSupportWeights_iff.mpr ⟨yw, hyw_dual, by simp [hyw_last], rfl⟩
      · omega
    have hd2_mem := Nat.sInf_mem (Finset.coe_nonempty.mpr hS_ne)
    rw [Finset.mem_coe, Finset.mem_filter, mem_dualExtendedSupportWeights_iff] at hd2_mem
    obtain ⟨⟨y, hy_dual, hy_last, hy_wt⟩, hy_gt⟩ := hd2_mem
    have hd2_eq :
        deltaTwoParam G i =
          sInf (((dualExtendedSupportWeights G i).filter (fun w ↦ deltaOneParam G i < w) :
            Finset ℕ) : Set ℕ) := by
      rw [deltaTwoParam_def]
      dsimp only
      split_ifs
      rfl
    rw [hd2_eq]
    let c : F := -(y (Fin.last n))⁻¹
    have hc_ne : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hy_last)
    let y' : Fin (n + 1) → F := c • y
    have hy'_dual : y' ∈ (extendedGenMatrix G i).generatedBy.euclideanDual :=
      Submodule.smul_mem _ c hy_dual
    have hy'_last : y' (Fin.last n) = -1 := by
      simp [y', c, inv_mul_cancel₀ hy_last]
    have hy'_wt : hammingNorm y' = deltaTwoParam G i := by
      rw [hd2_eq, hammingNorm_smul_ne_zero hc_ne y, hy_wt]
    let z : Fin n → F := fun j ↦ y' (Fin.castSucc j) - x₀ (Fin.castSucc j)
    have hz_dual : z ∈ G.generatedBy.euclideanDual := by
      rw [mem_euclideanDual_generatedBy_iff]
      rw [mem_euclideanDual_extendedGenMatrix_iff] at hy'_dual hx₀_dual
      ext r
      simp only [Pi.zero_apply]
      have h1 := congrFun hy'_dual r
      have h2 := congrFun hx₀_dual r
      simp only [Pi.zero_apply] at h1 h2
      have h1' :
          (∑ j : Fin n, G r j * y' (Fin.castSucc j)) +
            y' (Fin.last n) * (Pi.single i (1 : F) : Fin k → F) r = 0 := by
        simpa [Matrix.mulVec, dotProduct] using h1
      have h2' :
          (∑ j : Fin n, G r j * x₀ (Fin.castSucc j)) +
            x₀ (Fin.last n) * (Pi.single i (1 : F) : Fin k → F) r = 0 := by
        simpa [Matrix.mulVec, dotProduct] using h2
      rw [hy'_last] at h1'
      rw [hx₀_last] at h2'
      have hz_sum : (G *ᵥ z) r =
          (∑ j : Fin n, G r j * y' (Fin.castSucc j)) -
            (∑ j : Fin n, G r j * x₀ (Fin.castSucc j)) := by
        simp [Matrix.mulVec, dotProduct, z, mul_sub, Finset.sum_sub_distrib]
      rw [hz_sum]
      linear_combination h1' - h2'
    have hz_ne0 : z ≠ 0 := by
      intro hz0
      have hy'_eq : y' = x₀ := by
        ext u
        refine Fin.lastCases ?_ (fun j ↦ sub_eq_zero.mp (congrFun hz0 j)) u
        rw [hy'_last, hx₀_last]
      rw [hy'_eq, hx₀_wt, hd2_eq] at hy'_wt
      omega
    have hz_wt_le : hammingNorm z ≤ hammingNorm y' := by
      rw [hammingNorm_eq_ncard_support, hammingNorm_eq_ncard_support]
      let py' : Fin n → F := fun j ↦ y' (Fin.castSucc j)
      have hpy'_wt : (Function.support py').ncard + 1 = (Function.support y').ncard := by
        have hsupp :
            Function.support y' =
              insert (Fin.last n) (Fin.castSucc '' Function.support py') := by
          ext u
          refine Fin.lastCases (by simp [hy'_last]) (fun j ↦ by simp [py']) u
        rw [hsupp, Set.ncard_insert_of_notMem (by simp),
          Set.ncard_image_of_injective _ (Fin.castSucc_injective n)]
      have hsub :
          Function.support z ⊆ insert (Fin.castLE hkn.le i) (Function.support py') := by
        intro j hj
        rw [Function.mem_support] at hj
        rw [Set.mem_insert_iff, Function.mem_support]
        by_cases hji : j = Fin.castLE hkn.le i
        · exact Or.inl hji
        · right
          intro hpy0
          have hji' : Fin.castSucc j ≠ i₀ := fun h ↦ hji (Fin.castSucc_inj.mp h)
          have hx₀j : x₀ (Fin.castSucc j) = 0 := by
            simp [x₀, hji', Fin.castSucc_ne_last]
          simp [z, py', hpy0, hx₀j] at hj
      have hnc := (Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le _ _)
      omega
    have hd_le_z : dualDistance G ≤ hammingNorm z :=
      Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hz_dual hz_ne0
    omega
  exact ⟨hd1, homega, hd2⟩

end SecondDualDistanceBound

section FirstFromSecond

variable {F : Type*} [Field F] [Finite F] [DecidableEq F] {k n : ℕ}

/-- **Recovery of the First Dual Distance Bound for `d^⊥ ≥ 3`.**
When `G` is systematic and `d^⊥ ≥ 3`, the Second Dual Distance Bound immediately implies the First
Dual Distance Bound. -/
theorem first_dual_distance_bound_of_second_bound (hkn : k < n)
    {G : Matrix (Fin k) (Fin n) F} (hsys : IsSystematic hkn.le G)
    (hd : 3 ≤ dualDistance G) {R : RecoverySystem G} {lam : Fin k → ℝ}
    (hlam : lam ∈ serviceRateRegionOfSystem R 1) :
    ∑ i : Fin k, (min (lam i) 1 + ((dualDistance G : ℝ) - 1) * max 0 (lam i - 1)) ≤
      (n : ℝ) := by
  have : Fintype F := Fintype.ofFinite F
  have h2 := second_dual_distance_bound (G := G) (R := R) hlam
  refine le_trans ?_ h2
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨hd1, homega, hd2⟩ := systematic_params_of_three_le_dualDistance hkn hsys hd i
  have hd1R : (deltaOneParam G i : ℝ) = 2 := by exact_mod_cast hd1
  have homegaR : (omegaParam G i : ℝ) = 1 := by exact_mod_cast homega
  have hd2R : (dualDistance G : ℝ) ≤ (deltaTwoParam G i : ℝ) := by exact_mod_cast hd2
  have hlam_nonneg : 0 ≤ lam i := nonneg_of_mem_serviceRateRegionOfSystem hlam i
  have hmax : max 0 (lam i - 1) = lam i - min (lam i) 1 := by
    rcases le_total (lam i) 1 with hle | hge
    · simp [min_eq_left hle, max_eq_left (sub_nonpos.mpr hle)]
    · simp [min_eq_right hge, max_eq_right (sub_nonneg.mpr hge)]
  have hdiff_nonneg : 0 ≤ lam i - min (lam i) 1 := by
    rw [← hmax]; exact le_max_left 0 _
  rw [hd1R, homegaR, hmax]
  nlinarith

end FirstFromSecond

end Papers.arxiv_2201_07503
