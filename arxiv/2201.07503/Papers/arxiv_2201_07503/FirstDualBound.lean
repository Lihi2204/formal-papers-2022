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

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Papers.arxiv_2201_07503.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Total Capacity Bound and First Dual Distance Bound

This module formalizes Section IV and Subsection IV-A of Alfarano, Ravagnani, and Soljanin
(`arXiv:2201.07503v1`): the Total Capacity Bound on feasible rate allocations, the dual-codeword
characterization of recovery sets for systematic generator matrices, the First Dual Distance Bound
on the service rate region, and its specialization to systematic MDS codes.

## Main declarations

- `Papers.arxiv_2201_07503.total_capacity_bound`: sum of `|R| * λ_{i,R}` is at most `n` for any
  feasible allocation at unit server capacity.
- `Papers.arxiv_2201_07503.sum_demand_le_card_div_of_card_ge`: uniform lower bound `M > 0` on
  recovery-set cardinalities yields `∑ i, λ_i ≤ n / M`.
- `Papers.arxiv_2201_07503.IsSystematic`, `Papers.arxiv_2201_07503.dualDistance`: systematic
  generator matrices and minimum distance `d^⊥` of the Euclidean dual code.
- `Papers.arxiv_2201_07503.isRecoverySet_iff_mem_or_exists_dual`,
  `Papers.arxiv_2201_07503.isMinimalRecoverySet_iff_eq_singleton_or_exists_dual`: dual-codeword
  characterization of recovery sets for systematic `G`.
- `Papers.arxiv_2201_07503.mem_or_sub_le_card_of_isRecoverySet`,
  `Papers.arxiv_2201_07503.eq_singleton_or_sub_le_card_of_isMinimalRecoverySet`: recovery-set
  cardinality lower bound `|R| ≥ d^⊥ - 1` outside the systematic node `{i}`.
- `Papers.arxiv_2201_07503.first_dual_distance_bound`: the First Dual Distance Bound
  `∑ i, (min λ_i 1 + (d^⊥ - 1) * max 0 (λ_i - 1)) ≤ n`.
- `Papers.arxiv_2201_07503.mds_service_rate_bound`: specialization to systematic MDS codes with
  `d^⊥ - 1 = k`.

## Source correspondence

- `forarxiv.tex` (`arXiv:2201.07503v1`):
  - Section IV, Lemma (, Total Capacity Bound):
    `total_capacity_bound`.
  - Section IV, Remark (lines 466–471): `sum_demand_le_card_div_of_card_ge`.
  - Subsection IV-A, Notation (lines 496–501): `IsSystematic`, `dualDistance`.
  - Subsection IV-A, Proposition:
    `isRecoverySet_iff_mem_or_exists_dual`, `isMinimalRecoverySet_iff_eq_singleton_or_exists_dual`.
  - Subsection IV-A, Corollary:
    `mem_or_sub_le_card_of_isRecoverySet`, `eq_singleton_or_sub_le_card_of_isMinimalRecoverySet`.
  - Subsection IV-A, Theorem (, First Dual Distance Bound):
    `first_dual_distance_bound`.
  - Subsection IV-A, Corollary: `mds_service_rate_bound`.

## Formalization Notes

In `arXiv:2201.07503v1` (`forarxiv.tex:503-528`), Proposition `prop:dualcodewords` and Corollary
`cor:size_recovery` state `R = {i}` rather than `i ∈ R` for non-minimal recovery sets
`R ∈ R_i^{all}`. When `i ∈ R` and `R ≠ {i}`, `R` is trivially a recovery set for systematic `G`
even if `|R| < d^⊥ - 1`. Both statements hold verbatim for minimal recovery sets (`R ∈ R_i^{min}`)
and hold for all `R ∈ R_i^{all}` with `i ∈ R` in place of `R = {i}`; Theorem `thm:bounddualdis`
holds as stated. See `README.md#formalization-notes` and `Papers/arxiv_2201_07503/Errata.lean`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2201_07503

section TotalCapacityBound

variable {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι]

/-- **Total Capacity Bound.** For any recovery `G`-system `R` and any feasible allocation `alloc`
for `(R, 1)`, the weighted sum `∑ i, ∑ S ∈ R_i, |S| * λ_{i,S}` is at most `|ι|`. -/
theorem total_capacity_bound {G : Matrix κ ι F} {R : RecoverySystem G}
    (alloc : FeasibleAllocation R 1) :
    ∑ i : κ, ∑ S : {S : Finset ι // S ∈ R.sets i},
      (S.1.card : ℝ) * alloc.rate i S ≤ (Fintype.card ι : ℝ) := by
  classical
  have hsum_j :
      (∑ j : ι, ∑ i : κ, ∑ S : {S : Finset ι // S ∈ R.sets i},
        (@ite _ (j ∈ S.val) (Classical.dec _) (alloc.rate i S) 0)) ≤ (Fintype.card ι : ℝ) := by
    calc (∑ j : ι, ∑ i : κ, ∑ S : {S : Finset ι // S ∈ R.sets i},
          (@ite _ (j ∈ S.val) (Classical.dec _) (alloc.rate i S) 0))
        ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ alloc.server_cap j
      _ = (Fintype.card ι : ℝ) := by simp
  have hswap :
      (∑ j : ι, ∑ i : κ, ∑ S : {S : Finset ι // S ∈ R.sets i},
        (@ite _ (j ∈ S.val) (Classical.dec _) (alloc.rate i S) 0)) =
        ∑ i : κ, ∑ S : {S : Finset ι // S ∈ R.sets i},
          (S.1.card : ℝ) * alloc.rate i S := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hfilt :
        (∑ j : ι, @ite _ (j ∈ S.val) (Classical.dec _) (alloc.rate i S) 0) =
          ∑ _j ∈ Finset.univ.filter (fun j : ι ↦ j ∈ S.1), alloc.rate i S := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> rfl
    have hset : Finset.univ.filter (fun j : ι ↦ j ∈ S.1) = S.1 := by
      ext j; simp
    rw [hfilt, hset, Finset.sum_const, nsmul_eq_mul]
  rwa [← hswap]

/-- If every allowed recovery set in `R` has cardinality at least `M > 0`, then every demand vector
`lam ∈ Λ(R, 1)` satisfies `∑ i, lam i ≤ |ι| / M`. -/
theorem sum_demand_le_card_div_of_card_ge {G : Matrix κ ι F} {R : RecoverySystem G}
    {M : ℝ} (hM : 0 < M) (hcard : ∀ (i : κ) (S : Finset ι), S ∈ R.sets i → M ≤ (S.card : ℝ))
    {lam : κ → ℝ} (hlam : lam ∈ serviceRateRegionOfSystem R 1) :
    ∑ i : κ, lam i ≤ (Fintype.card ι : ℝ) / M := by
  obtain ⟨alloc, rfl⟩ := hlam
  rw [le_div_iff₀' hM]
  calc M * ∑ i : κ, alloc.demand i
      = ∑ i : κ, ∑ S : {S : Finset ι // S ∈ R.sets i}, M * alloc.rate i S := by
        simp_rw [FeasibleAllocation.demand_def, Finset.mul_sum]
    _ ≤ ∑ i : κ, ∑ S : {S : Finset ι // S ∈ R.sets i}, (S.1.card : ℝ) * alloc.rate i S :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun S _ ↦
          mul_le_mul_of_nonneg_right (hcard i S.1 S.2) (alloc.nonneg i S)
    _ ≤ (Fintype.card ι : ℝ) := total_capacity_bound alloc

end TotalCapacityBound

/-! ### Systematic matrices and dual distance -/

section SystematicAndDualDistance

/-- A `k × n` matrix `G` (`k ≤ n`) is *systematic* if its first `k` columns form the `k × k`
identity matrix. -/
def IsSystematic {F : Type*} [Field F] {k n : ℕ} (hk : k ≤ n)
    (G : Matrix (Fin k) (Fin n) F) : Prop :=
  ∀ i : Fin k, G.col (Fin.castLE hk i) = Pi.single i (1 : F)

/-- Definitional unfolding of `IsSystematic`. -/
lemma isSystematic_def {F : Type*} [Field F] {k n : ℕ} (hk : k ≤ n)
    (G : Matrix (Fin k) (Fin n) F) :
    IsSystematic hk G = ∀ i : Fin k, G.col (Fin.castLE hk i) = Pi.single i (1 : F) := rfl

/-- Characterization of `IsSystematic`. -/
@[simp, grind =] lemma isSystematic_iff {F : Type*} [Field F] {k n : ℕ} {hk : k ≤ n}
    {G : Matrix (Fin k) (Fin n) F} :
    IsSystematic hk G ↔ ∀ i : Fin k, G.col (Fin.castLE hk i) = Pi.single i (1 : F) := Iff.rfl

/-- Equivalent submatrix characterization `G.submatrix id (Fin.castLE hk) = 1` of `IsSystematic`. -/
theorem isSystematic_iff_submatrix_eq_one {F : Type*} [Field F] {k n : ℕ} {hk : k ≤ n}
    {G : Matrix (Fin k) (Fin n) F} :
    IsSystematic hk G ↔ G.submatrix id (Fin.castLE hk) = 1 := by
  constructor
  · intro h
    ext r i
    have hri := congrFun (h i) r
    simpa [Matrix.submatrix_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using hri
  · intro h i
    ext r
    have hri := congrFun (congrFun h r) i
    simpa [Matrix.submatrix_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using hri

/-- A systematic `k × n` matrix has linearly independent rows. -/
theorem IsSystematic.linearIndependent_row {F : Type*} [Field F] {k n : ℕ} {hk : k ≤ n}
    {G : Matrix (Fin k) (Fin n) F} (hsys : IsSystematic hk G) :
    LinearIndependent F G.row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hcol := congrFun ha (Fin.castLE hk i)
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Pi.zero_apply] at hcol
  have hrow : ∀ r : Fin k, G r (Fin.castLE hk i) = (Pi.single i (1 : F) : Fin k → F) r :=
    fun r ↦ congrFun (hsys i) r
  simp_rw [hrow] at hcol
  rw [Finset.sum_eq_single i] at hcol
  · simpa using hcol
  · intro r _ hr
    simp [Pi.single_eq_of_ne hr]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- A systematic `k × n` matrix has full row rank `k`. -/
theorem IsSystematic.rank_eq {F : Type*} [Field F] {k n : ℕ} {hk : k ≤ n}
    {G : Matrix (Fin k) (Fin n) F} (hsys : IsSystematic hk G) :
    G.rank = k := by
  rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hsys.linearIndependent_row,
    Fintype.card_fin]

/-- The *dual distance* `d^⊥` of a generator matrix `G` is the minimum Hamming distance of the
Euclidean dual `G.generatedBy.euclideanDual`. -/
noncomputable def dualDistance {F κ ι : Type*} [Field F] [DecidableEq F]
    [Fintype κ] [Fintype ι] (G : Matrix κ ι F) : ℕ :=
  (G.generatedBy.euclideanDual : Set (ι → F)).hammingMinDist

/-- Definitional unfolding of `dualDistance`. -/
lemma dualDistance_def {F κ ι : Type*} [Field F] [DecidableEq F]
    [Fintype κ] [Fintype ι] (G : Matrix κ ι F) :
    dualDistance G = (G.generatedBy.euclideanDual : Set (ι → F)).hammingMinDist := rfl

/-- Membership in `G.generatedBy.euclideanDual` is equivalent to `G *ᵥ x = 0`. -/
lemma mem_euclideanDual_generatedBy_iff {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι]
    {G : Matrix κ ι F} {x : ι → F} :
    x ∈ G.generatedBy.euclideanDual ↔ G *ᵥ x = 0 := by
  rw [Matrix.generatedBy_eq_span_rows, Submodule.mem_euclideanDual_span]
  constructor
  · intro h
    ext r
    simpa [Matrix.mulVec_apply] using h (Set.mem_range_self r)
  · rintro h _ ⟨r, rfl⟩
    simpa [Matrix.mulVec_apply] using congrFun h r

/-- `G.generatedBy.euclideanDual` equals `G.checkedBy`. -/
theorem euclideanDual_generatedBy_eq_checkedBy {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι]
    (G : Matrix κ ι F) :
    G.generatedBy.euclideanDual = G.checkedBy := by
  ext x
  rw [mem_euclideanDual_generatedBy_iff, Matrix.mem_checkedBy_iff]

/-- If `G : Matrix (Fin k) (Fin n) F` has `k < n` and no all-zero column, then `2 ≤ dualDistance G`.
-/
theorem two_le_dualDistance_of_col_ne_zero {F : Type*} [Field F] [DecidableEq F]
    {k n : ℕ} (hkn : k < n) {G : Matrix (Fin k) (Fin n) F}
    (hcol : ∀ j : Fin n, G.col j ≠ 0) :
    2 ≤ dualDistance G := by
  rw [dualDistance_def]
  have hne_bot : G.generatedBy.euclideanDual ≠ ⊥ := by
    intro hbot
    have hdim := Submodule.finrank_add_finrank_euclideanDual G.generatedBy
    rw [hbot, finrank_bot, add_zero, Matrix.finrank_generatedBy, Fintype.card_fin] at hdim
    have hrk : G.rank ≤ k := (Matrix.rank_le_card_height G).trans (by simp)
    omega
  have hpcm : TauCeti.LinearCode.IsParityCheckMatrix G.generatedBy.euclideanDual G := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_def, euclideanDual_generatedBy_eq_checkedBy]
  exact (TauCeti.LinearCode.two_le_hammingMinDist_iff_col_ne_zero hne_bot hpcm).mpr hcol

/-- **Dual-codeword characterization of recovery sets for systematic `G`.**
For a systematic matrix `G`, `R` is a recovery set for `i` if and only if either `i ∈ R` or there
exists a dual codeword `x ∈ C^⊥` with `supp(x) ⊆ R ∪ {i}` and `i ∈ supp(x)`. -/
theorem isRecoverySet_iff_mem_or_exists_dual {F : Type*} [Field F]
    {k n : ℕ} {hk : k ≤ n} {G : Matrix (Fin k) (Fin n) F}
    (hsys : IsSystematic hk G) {i : Fin k} {R : Finset (Fin n)} :
    TauCeti.IsRecoverySet G i R ↔
      Fin.castLE hk i ∈ R ∨
        ∃ x ∈ G.generatedBy.euclideanDual,
          Function.support x ⊆ (insert (Fin.castLE hk i) R : Set (Fin n)) ∧
            Fin.castLE hk i ∈ Function.support x := by
  classical
  let i₀ : Fin n := Fin.castLE hk i
  constructor
  · intro hR
    by_cases hiR : i₀ ∈ R
    · exact Or.inl hiR
    · right
      obtain ⟨c, hc⟩ := TauCeti.isRecoverySet_iff_exists_sum_smul.mp hR
      let x : Fin n → F := fun j ↦ if j = i₀ then -1 else if j ∈ R then c j else 0
      refine ⟨x, ?_, ?_, ?_⟩
      · rw [mem_euclideanDual_generatedBy_iff]
        ext r
        simp only [Pi.zero_apply]
        have hr_sum : (G *ᵥ x) r = ∑ j : Fin n, x j * G r j := by
          simp [Matrix.mulVec_apply, dotProduct, mul_comm]
        rw [hr_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hxi₀ : x i₀ = -1 := by simp [x]
        have hGi₀ : G r i₀ = (Pi.single i (1 : F) : Fin k → F) r := congrFun (hsys i) r
        have hrest :
            (∑ j ∈ Finset.univ.erase i₀, x j * G r j) = ∑ j ∈ R, c j * G r j := by
          have hsub : R ⊆ Finset.univ.erase i₀ := fun j hj ↦
            Finset.mem_erase.mpr ⟨fun hji ↦ hiR (hji ▸ hj), Finset.mem_univ j⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hji : j ≠ i₀ := fun hji ↦ hiR (hji ▸ hj)
            simp [x, hji, hj]
          · intro j hj_erase hjR
            have hji : j ≠ i₀ := (Finset.mem_erase.mp hj_erase).1
            dsimp only [x]
            split_ifs <;> simp_all
        have hcr : (∑ j ∈ R, c j * G r j) = (Pi.single i (1 : F) : Fin k → F) r := by
          have hcr' := congrFun hc r
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] using hcr'
        rw [hxi₀, hGi₀, hrest, hcr]
        ring
      · intro j hj
        rw [Function.mem_support] at hj
        simp only [Set.mem_insert_iff, Finset.mem_coe]
        by_cases hji : j = i₀
        · exact Or.inl hji
        · right
          by_contra hjR
          simp [x, hji, hjR] at hj
      · rw [Function.mem_support]
        change x i₀ ≠ 0
        simp [x]
  · rintro (hiR | ⟨x, hx_dual, hx_supp, hi_supp⟩)
    · rw [TauCeti.isRecoverySet_iff, ← hsys i]
      exact Submodule.subset_span ⟨i₀, Finset.mem_coe.mpr hiR, rfl⟩
    · by_cases hiR : i₀ ∈ R
      · rw [TauCeti.isRecoverySet_iff, ← hsys i]
        exact Submodule.subset_span ⟨i₀, Finset.mem_coe.mpr hiR, rfl⟩
      · rw [TauCeti.isRecoverySet_iff_exists_sum_smul]
        rw [mem_euclideanDual_generatedBy_iff] at hx_dual
        have hxi₀_ne : x i₀ ≠ 0 := Function.mem_support.mp hi_supp
        refine ⟨fun j ↦ -(x i₀)⁻¹ * x j, ?_⟩
        have hsum_univ : ∑ j : Fin n, x j • G.col j = 0 := by
          ext r
          have hr := congrFun hx_dual r
          simpa [Matrix.mulVec_apply, dotProduct, Finset.sum_apply, mul_comm] using hr
        have hsum_ins : ∑ j ∈ insert i₀ R, x j • G.col j = 0 := by
          rw [← hsum_univ]
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
          have hxj0 : x j = 0 := by
            by_contra hxj
            have hj_mem : j ∈ (insert i₀ R : Set (Fin n)) :=
              hx_supp (Function.mem_support.mpr hxj)
            exact hj_not (by simpa using hj_mem)
          simp [hxj0]
        rw [Finset.sum_insert hiR] at hsum_ins
        have hR_sum : ∑ j ∈ R, x j • G.col j = -(x i₀ • G.col i₀) :=
          eq_neg_of_add_eq_zero_right hsum_ins
        calc ∑ j ∈ R, (-(x i₀)⁻¹ * x j) • G.col j
            = (-(x i₀)⁻¹) • ∑ j ∈ R, x j • G.col j := by
              simp_rw [← smul_smul, ← Finset.smul_sum]
          _ = (-(x i₀)⁻¹) • (-(x i₀ • G.col i₀)) := by rw [hR_sum]
          _ = (x i₀)⁻¹ • (x i₀ • G.col i₀) := by rw [neg_smul, smul_neg, neg_neg]
          _ = G.col i₀ := inv_smul_smul₀ hxi₀_ne _
          _ = Pi.single i (1 : F) := hsys i

/-- When `i ∉ R`, `R` is a recovery set for `i` of systematic `G` iff there exists `x ∈ C^⊥` with
`supp(x) ⊆ R ∪ {i}` and `i ∈ supp(x)`. -/
theorem isRecoverySet_iff_exists_dual_of_notMem {F : Type*} [Field F]
    {k n : ℕ} {hk : k ≤ n} {G : Matrix (Fin k) (Fin n) F}
    (hsys : IsSystematic hk G) {i : Fin k} {R : Finset (Fin n)}
    (hiR : Fin.castLE hk i ∉ R) :
    TauCeti.IsRecoverySet G i R ↔
      ∃ x ∈ G.generatedBy.euclideanDual,
        Function.support x ⊆ (insert (Fin.castLE hk i) R : Set (Fin n)) ∧
          Fin.castLE hk i ∈ Function.support x := by
  rw [isRecoverySet_iff_mem_or_exists_dual hsys]
  exact or_iff_right hiR

/-- For an `i`-minimal recovery set `R` of systematic `G`, either `R = {i}` or there exists
`x ∈ C^⊥` with `supp(x) ⊆ R ∪ {i}` and `i ∈ supp(x)`. -/
theorem isMinimalRecoverySet_iff_eq_singleton_or_exists_dual {F : Type*} [Field F]
    {k n : ℕ} {hk : k ≤ n} {G : Matrix (Fin k) (Fin n) F}
    (hsys : IsSystematic hk G) {i : Fin k} {R : Finset (Fin n)}
    (hmin : TauCeti.IsMinimalRecoverySet G i R) :
    R = {Fin.castLE hk i} ∨
      ∃ x ∈ G.generatedBy.euclideanDual,
        Function.support x ⊆ (insert (Fin.castLE hk i) R : Set (Fin n)) ∧
          Fin.castLE hk i ∈ Function.support x := by
  rcases (isRecoverySet_iff_mem_or_exists_dual hsys).mp hmin.isRecoverySet with hiR | hex
  · left
    by_contra hne
    have hss : ({Fin.castLE hk i} : Finset (Fin n)) ⊂ R :=
      ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hiR, Ne.symm hne⟩
    have hsing : TauCeti.IsRecoverySet G i {Fin.castLE hk i} :=
      (isRecoverySet_iff_mem_or_exists_dual hsys).mpr (Or.inl (Finset.mem_singleton_self _))
    exact hmin.not_isRecoverySet_ssubset hss hsing
  · exact Or.inr hex

/-- **Cardinality lower bound on recovery sets for systematic `G`.**
If `G` is systematic and `R` is a recovery set for `i`, then either `i ∈ R` or `|R| ≥ d^⊥ - 1`. -/
theorem mem_or_sub_le_card_of_isRecoverySet {F : Type*} [Field F] [DecidableEq F]
    {k n : ℕ} {hk : k ≤ n} {G : Matrix (Fin k) (Fin n) F}
    (hsys : IsSystematic hk G) {i : Fin k} {R : Finset (Fin n)}
    (hR : TauCeti.IsRecoverySet G i R) :
    Fin.castLE hk i ∈ R ∨ dualDistance G - 1 ≤ R.card := by
  by_cases hiR : Fin.castLE hk i ∈ R
  · exact Or.inl hiR
  · right
    obtain ⟨x, hx_dual, hx_supp, hi_supp⟩ :=
      (isRecoverySet_iff_exists_dual_of_notMem hsys hiR).mp hR
    have hx_ne : x ≠ 0 := Function.ne_iff.mpr ⟨Fin.castLE hk i, Function.mem_support.mp hi_supp⟩
    have hd_le : dualDistance G ≤ hammingNorm x :=
      Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hx_dual hx_ne
    have hsupp_card : hammingNorm x ≤ R.card + 1 := by
      rw [TauCeti.hammingNorm_eq_ncard_support]
      have hnc : (Function.support x).ncard ≤ (insert (Fin.castLE hk i) R : Set (Fin n)).ncard :=
        Set.ncard_le_ncard hx_supp
      rw [← Finset.coe_insert, Set.ncard_coe_finset, Finset.card_insert_of_notMem hiR] at hnc
      exact hnc
    omega

/-- For an `i`-minimal recovery set `R` of systematic `G`, either `R = {i}` or `|R| ≥ d^⊥ - 1`. -/
theorem eq_singleton_or_sub_le_card_of_isMinimalRecoverySet {F : Type*} [Field F] [DecidableEq F]
    {k n : ℕ} {hk : k ≤ n} {G : Matrix (Fin k) (Fin n) F}
    (hsys : IsSystematic hk G) {i : Fin k} {R : Finset (Fin n)}
    (hmin : TauCeti.IsMinimalRecoverySet G i R) :
    R = {Fin.castLE hk i} ∨ dualDistance G - 1 ≤ R.card := by
  rcases mem_or_sub_le_card_of_isRecoverySet hsys hmin.isRecoverySet with hiR | hcard
  · left
    by_contra hne
    have hss : ({Fin.castLE hk i} : Finset (Fin n)) ⊂ R :=
      ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hiR, Ne.symm hne⟩
    have hsing : TauCeti.IsRecoverySet G i {Fin.castLE hk i} :=
      (isRecoverySet_iff_mem_or_exists_dual hsys).mpr (Or.inl (Finset.mem_singleton_self _))
    exact hmin.not_isRecoverySet_ssubset hss hsing
  · exact Or.inr hcard

/-- **First Dual Distance Bound.** For a systematic `k × n` generator matrix `G` (`k < n`) with no
all-zero columns and any recovery `G`-system `R`, every `λ ∈ Λ(R, 1)` satisfies
`∑ i, (min λ_i 1 + (d^⊥ - 1) * max 0 (λ_i - 1)) ≤ n`. -/
theorem first_dual_distance_bound {F : Type*} [Field F] [DecidableEq F]
    {k n : ℕ} (hkn : k < n) {G : Matrix (Fin k) (Fin n) F}
    (hsys : IsSystematic hkn.le G) (hcol : ∀ j : Fin n, G.col j ≠ 0)
    {R : RecoverySystem G} {lam : Fin k → ℝ}
    (hlam : lam ∈ serviceRateRegionOfSystem R 1) :
    ∑ i : Fin k, (min (lam i) 1 + ((dualDistance G : ℝ) - 1) * max 0 (lam i - 1)) ≤
      (n : ℝ) := by
  classical
  obtain ⟨alloc, rfl⟩ := hlam
  have hd2 : (2 : ℝ) ≤ (dualDistance G : ℝ) := by
    exact_mod_cast two_le_dualDistance_of_col_ne_zero hkn hcol
  let s : Fin k → ℝ := fun i ↦
    ∑ S : {S : Finset (Fin n) // S ∈ R.sets i},
      @ite _ (Fin.castLE hkn.le i ∈ S.val) (Classical.dec _) (alloc.rate i S) 0
  have hs_le_demand : ∀ i : Fin k, s i ≤ alloc.demand i := fun i ↦
    Finset.sum_le_sum fun S _ ↦ by
      split_ifs <;> [exact le_rfl; exact alloc.nonneg i S]
  have hs_le_one : ∀ i : Fin k, s i ≤ 1 := fun i ↦ by
    let term : ∀ (i' : Fin k), {S : Finset (Fin n) // S ∈ R.sets i'} → ℝ := fun i' S ↦
      @ite _ (Fin.castLE hkn.le i ∈ S.val) (Classical.dec _) (alloc.rate i' S) 0
    have hterm_nonneg :
        ∀ (i' : Fin k) (S : {S : Finset (Fin n) // S ∈ R.sets i'}), 0 ≤ term i' S := by
      intro i' S
      dsimp only [term]
      split_ifs
      · exact alloc.nonneg i' S
      · exact le_rfl
    calc s i
        ≤ ∑ i' : Fin k, ∑ S : {S : Finset (Fin n) // S ∈ R.sets i'}, term i' S :=
          Finset.single_le_sum
            (f := fun i' : Fin k ↦ ∑ S : {S : Finset (Fin n) // S ∈ R.sets i'}, term i' S)
            (fun i' _ ↦ Finset.sum_nonneg fun S _ ↦ hterm_nonneg i' S)
            (Finset.mem_univ i)
      _ ≤ 1 := alloc.server_cap (Fin.castLE hkn.le i)
  have hs_le_min : ∀ i : Fin k, s i ≤ min (alloc.demand i) 1 := fun i ↦
    le_min (hs_le_demand i) (hs_le_one i)
  have hterm : ∀ i : Fin k,
      min (alloc.demand i) 1 + ((dualDistance G : ℝ) - 1) * max 0 (alloc.demand i - 1) ≤
        ∑ S : {S : Finset (Fin n) // S ∈ R.sets i}, (S.1.card : ℝ) * alloc.rate i S := by
    intro i
    have hsplit :
        (∑ S : {S : Finset (Fin n) // S ∈ R.sets i}, (S.1.card : ℝ) * alloc.rate i S) =
          (∑ S : {S : Finset (Fin n) // S ∈ R.sets i},
            @ite _ (Fin.castLE hkn.le i ∈ S.val) (Classical.dec _)
              ((S.1.card : ℝ) * alloc.rate i S) 0) +
          (∑ S : {S : Finset (Fin n) // S ∈ R.sets i},
            @ite _ (Fin.castLE hkn.le i ∉ S.val) (Classical.dec _)
              ((S.1.card : ℝ) * alloc.rate i S) 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      split_ifs <;> ring
    have hpart1 :
        s i ≤ ∑ S : {S : Finset (Fin n) // S ∈ R.sets i},
          @ite _ (Fin.castLE hkn.le i ∈ S.val) (Classical.dec _)
            ((S.1.card : ℝ) * alloc.rate i S) 0 := by
      refine Finset.sum_le_sum fun S _ ↦ ?_
      split_ifs with hiS
      · have hcard1 : (1 : ℝ) ≤ (S.1.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨Fin.castLE hkn.le i, hiS⟩
        exact le_mul_of_one_le_left (alloc.nonneg i S) hcard1
      · exact le_rfl
    have hpart2 :
        ((dualDistance G : ℝ) - 1) * (alloc.demand i - s i) ≤
          ∑ S : {S : Finset (Fin n) // S ∈ R.sets i},
            @ite _ (Fin.castLE hkn.le i ∉ S.val) (Classical.dec _)
              ((S.1.card : ℝ) * alloc.rate i S) 0 := by
      have hdiff :
          alloc.demand i - s i =
            ∑ S : {S : Finset (Fin n) // S ∈ R.sets i},
              @ite _ (Fin.castLE hkn.le i ∉ S.val) (Classical.dec _) (alloc.rate i S) 0 := by
        rw [FeasibleAllocation.demand_def]
        dsimp only [s]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        split_ifs <;> ring
      rw [hdiff, Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      split_ifs with hiS
      · simp
      · rcases mem_or_sub_le_card_of_isRecoverySet hsys (R.isRecoverySet i S.1 S.2) with hmem | hge
        · exact False.elim (hiS hmem)
        · have hgeR : (dualDistance G : ℝ) - 1 ≤ (S.1.card : ℝ) := by
            have hd1 : 1 ≤ dualDistance G := by
              have : 2 ≤ dualDistance G := two_le_dualDistance_of_col_ne_zero hkn hcol
              omega
            have hcast : ((dualDistance G - 1 : ℕ) : ℝ) ≤ (S.1.card : ℝ) := by exact_mod_cast hge
            rwa [Nat.cast_sub hd1, Nat.cast_one] at hcast
          exact mul_le_mul_of_nonneg_right hgeR (alloc.nonneg i S)
    have halg :
        min (alloc.demand i) 1 + ((dualDistance G : ℝ) - 1) * max 0 (alloc.demand i - 1) ≤
          s i + ((dualDistance G : ℝ) - 1) * (alloc.demand i - s i) := by
      have hmax : max 0 (alloc.demand i - 1) = alloc.demand i - min (alloc.demand i) 1 := by
        rcases le_total (alloc.demand i) 1 with hle | hge
        · simp [min_eq_left hle, max_eq_left (sub_nonpos.mpr hle)]
        · simp [min_eq_right hge, max_eq_right (sub_nonneg.mpr hge)]
      rw [hmax]
      have hle_m := hs_le_min i
      nlinarith
    linarith [hsplit, hpart1, hpart2, halg]
  calc ∑ i : Fin k,
        (min (alloc.demand i) 1 + ((dualDistance G : ℝ) - 1) * max 0 (alloc.demand i - 1))
      ≤ ∑ i : Fin k, ∑ S : {S : Finset (Fin n) // S ∈ R.sets i},
          (S.1.card : ℝ) * alloc.rate i S := Finset.sum_le_sum fun i _ ↦ hterm i
    _ ≤ (Fintype.card (Fin n) : ℝ) := total_capacity_bound alloc
    _ = (n : ℝ) := by simp

/-- **MDS Service Rate Bound.** If `G` is systematic (`1 ≤ k < n`) and generates an MDS code,
then `d^⊥ = k + 1` and every `λ ∈ Λ(R, 1)` satisfies
`∑ i, (min λ_i 1 + k * max 0 (λ_i - 1)) ≤ n`. -/
theorem mds_service_rate_bound {F : Type*} [Field F] [DecidableEq F]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) {G : Matrix (Fin k) (Fin n) F}
    (hsys : IsSystematic hkn.le G) (hmds : TauCeti.IsMDS G.generatedBy)
    {R : RecoverySystem G} {lam : Fin k → ℝ}
    (hlam : lam ∈ serviceRateRegionOfSystem R 1) :
    ∑ i : Fin k, (min (lam i) 1 + (k : ℝ) * max 0 (lam i - 1)) ≤ (n : ℝ) := by
  have hfinrank : Module.finrank F G.generatedBy = k := by
    rw [Matrix.finrank_generatedBy, hsys.rank_eq]
  have htop : G.generatedBy ≠ ⊤ := by
    intro htop
    have h := congrArg (fun C : TauCeti.LinearCode F (Fin n) ↦ Module.finrank F C) htop
    rw [hfinrank, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  have hdual_mds : TauCeti.IsMDS G.generatedBy.euclideanDual := hmds.euclideanDual htop
  have hdual_dim : Module.finrank F G.generatedBy.euclideanDual = n - k := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual G.generatedBy
    rw [hfinrank, Fintype.card_fin] at hsum
    omega
  have hd_eq : dualDistance G = k + 1 := by
    rw [dualDistance_def, hdual_mds.hammingMinDist_eq, hdual_dim, Fintype.card_fin]
    omega
  have hcol : ∀ j : Fin n, G.col j ≠ 0 := by
    have hpcm : TauCeti.LinearCode.IsParityCheckMatrix G.generatedBy.euclideanDual G := by
      rw [TauCeti.LinearCode.isParityCheckMatrix_def, euclideanDual_generatedBy_eq_checkedBy]
    refine (TauCeti.LinearCode.two_le_hammingMinDist_iff_col_ne_zero hdual_mds.ne_bot hpcm).mp ?_
    rw [← dualDistance_def, hd_eq]
    omega
  have hbound := first_dual_distance_bound hkn hsys hcol hlam
  simpa [hd_eq] using hbound

end SystematicAndDualDistance

end Papers.arxiv_2201_07503
