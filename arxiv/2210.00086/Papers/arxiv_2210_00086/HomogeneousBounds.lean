module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Mandel, Alexander Ushakov, "The
   Diophantine problem for systems of algebraic equations with exponents", arXiv:2210.00086,
   https://arxiv.org/abs/2210.00086, DOI: https://doi.org/10.1016/j.jalgebra.2023.08.025.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00086.SingleEquationBounds
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Cluster Structures, Non-Separability, and Span Bounds (`arXiv:2210.00086`, §4)

This module formalizes Section 4 of Mandel–Ushakov (`arXiv:2210.00086v2`), proving:

1. **Cluster decomposition and shifting (`§4`)**:
   - `exists_clusterDecomp_of_isZeroSubsum` and `exists_isClusterStructure_of_isSolution`:
     every solution of a homogeneous system admits a pairwise-disjoint cover by minimal
     zero-subsum clusters (`(C1)`–`(C2)`).
   - `isClusterStructure_add_sum_clusterDelta` and `isSolution_add_sum_clusterDelta`
     (`Lemma 4.1`, `le:shift-blocks2`): shifting clusters by arbitrary integer multiples of
     `blockDelta J` preserves solutions and cluster structures.
2. **Non-separability and compatible blocks (`§4.1`)**:
   - `IsNonSeparable`, `non_separable_length` (`Lemma 4.2`, `le:non-separable-length`): if a
     finite collection of nonempty integer sets has order-connected interval union, the total
     span is at most the sum of individual spans.
   - `exists_compatible_blockStructure` and `non_separable_blocks` (`Lemma 4.3`,
     `le:non-separable-blocks`): every cluster structure refines to compatible equation-wise
     block structures, and the blocks inside each cluster are non-separable.
3. **System maximum-span bounds and `NP`-certificates (`§4.1–4.2`)**:
   - `bddAbove_maxSpanSys_set` and `maxSpanSys_le_mul_sup_eqAt` (`Proposition 4.4`,
     `pr:cluster-length-bound`): `maxSpanSys E ≤ s * k * sup_i maxSpanEq (E.eqAt i)`.
   - `maxSpanSys_le_poly_uniformSize` and `maxSpanSys_le_poly_uniformSize_of_hasIntCoeffs`
     (`Corollary 4.5`, `co:mspan-poly`): polynomial `maxSpanSys` bounds in `uniformSize E`.
   - `exists_bounded_solution_of_isPureNonROU` (`Theorem 4.6`, `th:Semenov-NP2`): bounded
     nonnegative solution `0 ≤ x_j ≤ maxSpanSys E`.
-/

public section

namespace Papers.arxiv_2210_00086

/-! ### Section 4: Cluster Decomposition and Cluster Shifting (`le:shift-blocks2`) -/

private lemma isSysZeroSubsum_sdiff {s k : ℕ} {E : ExpSystem s k} {x : Fin k → ℤ}
    {S I : Finset (Fin k)} (hIS : I ⊆ S) (hS : E.IsZeroSubsum x S)
    (hI : E.IsZeroSubsum x I) : E.IsZeroSubsum x (S \ I) := by
  rw [ExpSystem.isZeroSubsum_iff] at hS hI ⊢
  intro i
  have hsplit := Finset.sum_sdiff hIS (f := fun j ↦ E.lhsCoeff i j * (E.base i) ^ (x j))
  rw [hI i, hS i, add_zero] at hsplit
  exact hsplit

private lemma exists_clusterDecomp_aux {s k : ℕ} (E : ExpSystem s k) (x : Fin k → ℤ) :
    ∀ n : ℕ, ∀ S : Finset (Fin k), S.card = n → E.IsZeroSubsum x S →
      ∃ 𝒥 : Finset (Finset (Fin k)),
        (∀ J ∈ 𝒥, E.IsCluster x J) ∧
        (𝒥 : Set (Finset (Fin k))).PairwiseDisjoint id ∧
        𝒥.biUnion id = S := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hS
    rcases S.eq_empty_or_nonempty with rfl | hS_ne
    · exact ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp, by simp⟩
    · classical
      let cand : Finset (Finset (Fin k)) :=
        S.powerset.filter (fun J ↦ J.Nonempty ∧ E.IsZeroSubsum x J)
      have hS_mem : S ∈ cand :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hS_ne, hS⟩
      obtain ⟨J₀, hJ₀_mem, hJ₀_min⟩ := Finset.exists_min_image cand Finset.card ⟨S, hS_mem⟩
      have hJ₀_sub : J₀ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ₀_mem).1
      have hJ₀_ne : J₀.Nonempty := (Finset.mem_filter.mp hJ₀_mem).2.1
      have hJ₀_zero : E.IsZeroSubsum x J₀ := (Finset.mem_filter.mp hJ₀_mem).2.2
      have hJ₀_cluster : E.IsCluster x J₀ := by
        refine (ExpSystem.isCluster_iff E x J₀).mpr
          ⟨hJ₀_ne, hJ₀_zero, fun J' hJ'_ne hJ'_ssub hJ'_z ↦ ?_⟩
        have hJ'_mem : J' ∈ cand := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (hJ'_ssub.subset.trans hJ₀_sub), hJ'_ne, hJ'_z⟩
        have hle := hJ₀_min J' hJ'_mem
        have hlt := Finset.card_lt_card hJ'_ssub
        omega
      have hsdiff_lt : (S \ J₀).card < n := by
        rw [← hcard, Finset.card_sdiff_of_subset hJ₀_sub]
        have hpos : 0 < J₀.card := Finset.card_pos.mpr hJ₀_ne
        have hle : J₀.card ≤ S.card := Finset.card_le_card hJ₀_sub
        omega
      obtain ⟨𝒥', h𝒥'_cl, h𝒥'_disj, h𝒥'_uni⟩ :=
        ih (S \ J₀).card hsdiff_lt (S \ J₀) rfl (isSysZeroSubsum_sdiff hJ₀_sub hS hJ₀_zero)
      refine ⟨insert J₀ 𝒥', fun J hJ ↦ ?_, ?_, ?_⟩
      · rcases Finset.mem_insert.mp hJ with rfl | hJ'
        · exact hJ₀_cluster
        · exact h𝒥'_cl J hJ'
      · rw [Finset.coe_insert]
        refine h𝒥'_disj.insert fun J hJ _ ↦ ?_
        have hJ_sub : J ⊆ S \ J₀ := h𝒥'_uni ▸ Finset.subset_biUnion_of_mem id hJ
        exact disjoint_sdiff_self_right.mono_right hJ_sub
      · rw [Finset.biUnion_insert, id_eq, h𝒥'_uni, Finset.union_sdiff_of_subset hJ₀_sub]

/-- Every index subset `S : Finset (Fin k)` satisfying condition `(C1)` (`IsZeroSubsum`) admits a
pairwise-disjoint cover by clusters (`IsCluster`). -/
theorem exists_clusterDecomp_of_isZeroSubsum {s k : ℕ} (E : ExpSystem s k) (x : Fin k → ℤ)
    (S : Finset (Fin k)) (hS : E.IsZeroSubsum x S) :
    ∃ 𝒥 : Finset (Finset (Fin k)),
      (∀ J ∈ 𝒥, E.IsCluster x J) ∧
      (𝒥 : Set (Finset (Fin k))).PairwiseDisjoint id ∧
      𝒥.biUnion id = S :=
  exists_clusterDecomp_aux E x S.card S rfl hS

/-- Every solution `x` of a homogeneous system `E` admits a cluster structure `𝒥`. -/
theorem exists_isClusterStructure_of_isSolution {s k : ℕ} {E : ExpSystem s k}
    (hHom : E.IsHomogeneous) {x : Fin k → ℤ} (hx : E.IsSolution x) :
    ∃ 𝒥 : Finset (Finset (Fin k)), E.IsClusterStructure x 𝒥 := by
  have huniv : E.IsZeroSubsum x Finset.univ := by
    rw [ExpSystem.isZeroSubsum_iff]
    intro i
    have hxi := (ExpSystem.isSolution_iff E x).mp hx i
    rwa [ExpSystem.rhsCoeff_eq_zero_of_isHomogeneous hHom i] at hxi
  obtain ⟨𝒥, h1, h2, h3⟩ := exists_clusterDecomp_of_isZeroSubsum E x Finset.univ huniv
  exact ⟨𝒥, (ExpSystem.isClusterStructure_iff E x 𝒥).mpr ⟨h1, h2, h3⟩⟩

private lemma sys_sum_mul_blockDelta_eq {k : ℕ} {𝒥 : Finset (Finset (Fin k))}
    (hdisj : (𝒥 : Set (Finset (Fin k))).PairwiseDisjoint id)
    (β : Finset (Fin k) → ℤ) {J₀ : Finset (Fin k)} (hJ₀ : J₀ ∈ 𝒥) {j : Fin k} (hj : j ∈ J₀) :
    ∑ J ∈ 𝒥, β J * blockDelta J j = β J₀ := by
  rw [Finset.sum_eq_single J₀]
  · simp [blockDelta_def, hj]
  · intro J hJ hne
    have hnj : j ∉ J := Finset.disjoint_right.mp (hdisj hJ hJ₀ hne) hj
    simp [blockDelta_def, hnj]
  · exact fun habs ↦ absurd hJ₀ habs

private lemma isSysZeroSubsum_add_const_of_subset {s k : ℕ} {E : ExpSystem s k} {x x' : Fin k → ℤ}
    {J₀ J' : Finset (Fin k)} (hJJ₀ : J' ⊆ J₀) (c : ℤ)
    (hx' : ∀ j ∈ J₀, x' j = x j + c) :
    E.IsZeroSubsum x' J' ↔ E.IsZeroSubsum x J' := by
  rw [ExpSystem.isZeroSubsum_iff, ExpSystem.isZeroSubsum_iff]
  refine forall_congr' fun i ↦ ?_
  have hbase0 : E.base i ≠ 0 := E.base_ne_zero i
  have hpow0 : (E.base i) ^ c ≠ 0 := zpow_ne_zero c hbase0
  have hsum : (∑ j ∈ J', E.lhsCoeff i j * (E.base i) ^ (x' j)) =
      (∑ j ∈ J', E.lhsCoeff i j * (E.base i) ^ (x j)) * (E.base i) ^ c := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hx' j (hJJ₀ hj), zpow_add₀ hbase0, mul_assoc]
  rw [hsum, mul_eq_zero, or_iff_left hpow0]

/-- Shifting each cluster `J ∈ 𝒥` of a cluster structure by an arbitrary integer `β J`
preserves the cluster structure (`Lemma 4.1`). -/
theorem isClusterStructure_add_sum_clusterDelta {s k : ℕ} {E : ExpSystem s k} {x : Fin k → ℤ}
    {𝒥 : Finset (Finset (Fin k))} (h𝒥 : E.IsClusterStructure x 𝒥) (β : Finset (Fin k) → ℤ) :
    E.IsClusterStructure (fun j ↦ x j + ∑ J ∈ 𝒥, β J * blockDelta J j) 𝒥 := by
  obtain ⟨hcl, hdisj, huni⟩ := (ExpSystem.isClusterStructure_iff E x 𝒥).mp h𝒥
  set x' : Fin k → ℤ := fun j ↦ x j + ∑ J ∈ 𝒥, β J * blockDelta J j
  refine (ExpSystem.isClusterStructure_iff E x' 𝒥).mpr ⟨fun J₀ hJ₀ ↦ ?_, hdisj, huni⟩
  obtain ⟨hJ₀_ne, hJ₀_z, hJ₀_min⟩ := (ExpSystem.isCluster_iff E x J₀).mp (hcl J₀ hJ₀)
  have hx'_on : ∀ j ∈ J₀, x' j = x j + β J₀ := fun j hj ↦ by
    simp only [x', sys_sum_mul_blockDelta_eq hdisj β hJ₀ hj]
  refine (ExpSystem.isCluster_iff E x' J₀).mpr ⟨hJ₀_ne, ?_, fun J' hJ'_ne hJ'_ssub ↦ ?_⟩
  · exact (isSysZeroSubsum_add_const_of_subset Finset.Subset.rfl (β J₀) hx'_on).mpr hJ₀_z
  · rw [isSysZeroSubsum_add_const_of_subset hJ'_ssub.subset (β J₀) hx'_on]
    exact hJ₀_min J' hJ'_ne hJ'_ssub

/-- **Lemma 4.1 (`le:shift-blocks2`)**: shifting each cluster `J ∈ 𝒥` of a homogeneous system
solution `x` by an arbitrary integer `β J` yields another solution of `E`. -/
theorem isSolution_add_sum_clusterDelta {s k : ℕ} {E : ExpSystem s k} (hHom : E.IsHomogeneous)
    {x : Fin k → ℤ} {𝒥 : Finset (Finset (Fin k))} (h𝒥 : E.IsClusterStructure x 𝒥)
    (β : Finset (Fin k) → ℤ) :
    E.IsSolution (fun j ↦ x j + ∑ J ∈ 𝒥, β J * blockDelta J j) := by
  have h𝒥' := isClusterStructure_add_sum_clusterDelta h𝒥 β
  obtain ⟨hcl', hdisj', huni'⟩ := (ExpSystem.isClusterStructure_iff E _ 𝒥).mp h𝒥'
  rw [ExpSystem.isSolution_iff]; intro i
  rw [ExpSystem.rhsCoeff_eq_zero_of_isHomogeneous hHom i, ← huni',
    Finset.sum_biUnion (fun J₁ hJ₁ J₂ hJ₂ hne ↦ hdisj' hJ₁ hJ₂ hne)]
  exact Finset.sum_eq_zero fun J hJ ↦ ((ExpSystem.isCluster_iff E _ J).mp (hcl' J hJ)).2.1 i

/-! ### Section 4.1: Non-Separability and Compatible Block Structures (`le:non-separable-length`,
`le:non-separable-blocks`) -/

/-- A finite collection `A` of nonempty subsets of `ℤ` indexed by `i ∈ S` is *non-separable*
if the union of closed real intervals `⋃ i ∈ S, [min(A i), max(A i)]` is order-connected (an
interval in `ℝ`). -/
def IsNonSeparable {ι : Type*} (S : Finset ι) (A : ι → Finset ℤ)
    (hA : ∀ i ∈ S, (A i).Nonempty) : Prop :=
  Set.OrdConnected
    (⋃ (i : ι) (hi : i ∈ S),
      Set.Icc (((A i).min' (hA i hi) : ℤ) : ℝ) (((A i).max' (hA i hi) : ℤ) : ℝ))

theorem isNonSeparable_iff {ι : Type*} (S : Finset ι) (A : ι → Finset ℤ)
    (hA : ∀ i ∈ S, (A i).Nonempty) :
    IsNonSeparable S A hA ↔
      Set.OrdConnected
        (⋃ (i : ι) (hi : i ∈ S),
          Set.Icc (((A i).min' (hA i hi) : ℤ) : ℝ) (((A i).max' (hA i hi) : ℤ) : ℝ)) := by
  rfl

/-- **Lemma 4.2 (`le:non-separable-length`)**: if `A` is a nonempty non-separable collection of
nonempty finite sets of integers indexed by `i ∈ S`, then `max(⋃ A) - min(⋃ A)` is at most
`∑ i ∈ S, (max(A i) - min(A i))`. -/
theorem non_separable_length {ι : Type*} (S : Finset ι) (A : ι → Finset ℤ)
    (hS : S.Nonempty) (hA : ∀ i ∈ S, (A i).Nonempty) (hNS : IsNonSeparable S A hA) :
    (S.biUnion A).max' (hS.biUnion hA) - (S.biUnion A).min' (hS.biUnion hA) ≤
      ∑ i ∈ S.attach, ((A i.1).max' (hA i.1 i.2) - (A i.1).min' (hA i.1 i.2)) := by
  classical
  let g : ι → ℤ := fun i ↦
    if hi : i ∈ S then (A i).max' (hA i hi) - (A i).min' (hA i hi) else 0
  have hg_nn : ∀ i : ι, 0 ≤ g i := fun i ↦ by
    dsimp only [g]; split_ifs with hi
    · exact sub_nonneg.mpr (Finset.min'_le _ _ (Finset.max'_mem _ (hA i hi)))
    · exact le_rfl
  have hS_attach : (∑ i ∈ S.attach, ((A i.1).max' (hA i.1 i.2) - (A i.1).min' (hA i.1 i.2))) =
      ∑ i ∈ S, g i := by
    have hrew : (∑ i ∈ S.attach, ((A i.1).max' (hA i.1 i.2) - (A i.1).min' (hA i.1 i.2))) =
        ∑ i ∈ S.attach, g i.1 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [g]; split_ifs with hi
      · rfl
      · exact absurd i.2 hi
    rw [hrew, Finset.sum_attach S g]
  rw [hS_attach]
  let U : Set ℝ := ⋃ (i : ι) (hi : i ∈ S),
    Set.Icc (((A i).min' (hA i hi) : ℤ) : ℝ) (((A i).max' (hA i hi) : ℤ) : ℝ)
  have hU_ord : Set.OrdConnected U := (isNonSeparable_iff S A hA).mp hNS
  let m_all : ℤ := (S.biUnion A).min' (hS.biUnion hA)
  let M_all : ℤ := (S.biUnion A).max' (hS.biUnion hA)
  obtain ⟨i_min, hi_min, hm_in⟩ :=
    Finset.mem_biUnion.mp (Finset.min'_mem (S.biUnion A) (hS.biUnion hA))
  obtain ⟨i_max, hi_max, hM_in⟩ :=
    Finset.mem_biUnion.mp (Finset.max'_mem (S.biUnion A) (hS.biUnion hA))
  have hm_U : (m_all : ℝ) ∈ U :=
    Set.mem_iUnion.mpr ⟨i_min, Set.mem_iUnion.mpr ⟨hi_min,
      ⟨by exact_mod_cast Finset.min'_le _ _ hm_in, by exact_mod_cast Finset.le_max' _ _ hm_in⟩⟩⟩
  have hM_U : (M_all : ℝ) ∈ U :=
    Set.mem_iUnion.mpr ⟨i_max, Set.mem_iUnion.mpr ⟨hi_max,
      ⟨by exact_mod_cast Finset.min'_le _ _ hM_in, by exact_mod_cast Finset.le_max' _ _ hM_in⟩⟩⟩
  have hstep : ∀ n : ℕ, ∀ T : Finset ι,
      T ⊆ S → T.Nonempty → (S \ T).card = n → m_all ∈ T.biUnion A →
      ∀ hT_ne : (T.biUnion A).Nonempty,
        (T.biUnion A).max' hT_ne - m_all ≤ ∑ i ∈ T, g i →
        M_all - m_all ≤ ∑ i ∈ S, g i := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hTS hT_ne hcard hmT hTU_ne hbound
      let M_T : ℤ := (T.biUnion A).max' hTU_ne
      by_cases hdone : M_all ≤ M_T
      · have hle_S : ∑ i ∈ T, g i ≤ ∑ i ∈ S, g i :=
          Finset.sum_le_sum_of_subset_of_nonneg hTS (fun i _ _ ↦ hg_nn i)
        linarith
      · have hlt : M_T < M_all := lt_of_not_ge hdone
        have hm_le_MT : m_all ≤ M_T := Finset.le_max' _ m_all hmT
        let c : ℝ := (M_T : ℝ) + 1 / 2
        have hc_mem : c ∈ U := by
          refine (Set.ordConnected_iff.mp hU_ord) (m_all : ℝ) hm_U (M_all : ℝ) hM_U
            (by exact_mod_cast le_trans hm_le_MT hlt.le) ⟨?_, ?_⟩
          · have h1 : (m_all : ℝ) ≤ (M_T : ℝ) := by exact_mod_cast hm_le_MT
            dsimp only [c]; linarith
          · have h1 : (M_T : ℝ) + 1 ≤ (M_all : ℝ) := by exact_mod_cast hlt
            dsimp only [c]; linarith
        obtain ⟨j, hc1⟩ := Set.mem_iUnion.mp hc_mem
        obtain ⟨hjS, hcj⟩ := Set.mem_iUnion.mp hc1
        dsimp only [c] at hcj
        have hmj_le : (A j).min' (hA j hjS) ≤ M_T := by
          by_contra! hgt
          have h1 : (M_T : ℝ) + 1 ≤ ((A j).min' (hA j hjS) : ℝ) := by exact_mod_cast hgt
          linarith [hcj.1]
        have hMT_lt_Mj : M_T < (A j).max' (hA j hjS) := by
          by_contra! hle
          have h1 : ((A j).max' (hA j hjS) : ℝ) ≤ (M_T : ℝ) := by exact_mod_cast hle
          linarith [hcj.2]
        have hj_not_T : j ∉ T := fun hjT ↦ by
          have hmem_T : (A j).max' (hA j hjS) ∈ T.biUnion A :=
            Finset.mem_biUnion.mpr ⟨j, hjT, Finset.max'_mem _ (hA j hjS)⟩
          have hle := Finset.le_max' (T.biUnion A) _ hmem_T
          change (A j).max' (hA j hjS) ≤ M_T at hle
          omega
        let T' : Finset ι := insert j T
        have hT'S : T' ⊆ S := Finset.insert_subset_iff.mpr ⟨hjS, hTS⟩
        have hT'_ne : T'.Nonempty := Finset.insert_nonempty j T
        have hssub : S \ T' ⊂ S \ T := Finset.ssubset_iff_subset_ne.mpr
          ⟨fun x hx ↦ by
            simp only [T', Finset.mem_sdiff, Finset.mem_insert, not_or] at hx ⊢
            exact ⟨hx.1, hx.2.2⟩,
          fun heq ↦ by
            have hj_in : j ∈ S \ T := Finset.mem_sdiff.mpr ⟨hjS, hj_not_T⟩
            rw [← heq] at hj_in
            simp [T'] at hj_in⟩
        have hcard_lt : (S \ T').card < n := hcard ▸ Finset.card_lt_card hssub
        have hmT' : m_all ∈ T'.biUnion A :=
          Finset.biUnion_subset_biUnion_of_subset_left A (Finset.subset_insert j T) hmT
        have hT'U_ne : (T'.biUnion A).Nonempty := hT'_ne.biUnion (fun i hi ↦ hA i (hT'S hi))
        have hMT'_le : (T'.biUnion A).max' hT'U_ne ≤ (A j).max' (hA j hjS) := by
          refine Finset.max'_le _ _ _ fun v hv ↦ ?_
          rcases Finset.mem_biUnion.mp hv with ⟨i, hiT', hvi⟩
          rcases Finset.mem_insert.mp hiT' with rfl | hiT
          · exact Finset.le_max' _ v hvi
          · have hle_MT : v ≤ M_T :=
              Finset.le_max' (T.biUnion A) v (Finset.mem_biUnion.mpr ⟨i, hiT, hvi⟩)
            omega
        have hbound' : (T'.biUnion A).max' hT'U_ne - m_all ≤ ∑ i ∈ T', g i := by
          have hsum_ins : ∑ i ∈ T', g i = g j + ∑ i ∈ T, g i := Finset.sum_insert hj_not_T
          have hgj : g j = (A j).max' (hA j hjS) - (A j).min' (hA j hjS) := by
            dsimp only [g]; split_ifs; rfl
          linarith
        exact ih (S \ T').card hcard_lt T' hT'S hT'_ne rfl hmT' hT'U_ne hbound'
  have hm_eq : (A i_min).min' (hA i_min hi_min) = m_all :=
    le_antisymm (Finset.min'_le _ _ hm_in)
      (Finset.min'_le _ _ (Finset.mem_biUnion.mpr
        ⟨i_min, hi_min, Finset.min'_mem _ (hA i_min hi_min)⟩))
  have hT0_uni : ({i_min} : Finset ι).biUnion A = A i_min := Finset.singleton_biUnion
  have hT0_bound : (({i_min} : Finset ι).biUnion A).max'
      ((Finset.singleton_nonempty i_min).biUnion fun i hi ↦
        hA i (Finset.singleton_subset_iff.mpr hi_min hi)) - m_all ≤
      ∑ i ∈ ({i_min} : Finset ι), g i := by
    rw [Finset.sum_singleton]
    have hgj : g i_min = (A i_min).max' (hA i_min hi_min) - (A i_min).min' (hA i_min hi_min) := by
      dsimp only [g]; split_ifs; rfl
    have hmax_le : (({i_min} : Finset ι).biUnion A).max'
        ((Finset.singleton_nonempty i_min).biUnion fun i hi ↦
          hA i (Finset.singleton_subset_iff.mpr hi_min hi)) ≤
        (A i_min).max' (hA i_min hi_min) := by
      refine Finset.max'_le _ _ _ fun v hv ↦ ?_
      rw [hT0_uni] at hv
      exact Finset.le_max' _ v hv
    linarith
  exact hstep (S \ {i_min}).card {i_min} (Finset.singleton_subset_iff.mpr hi_min)
    (Finset.singleton_nonempty i_min) rfl (by rw [hT0_uni]; exact hm_in) _ hT0_bound

private lemma eqAt_isZeroSubsum {s k : ℕ} (E : ExpSystem s k) (x : Fin k → ℤ)
    (J : Finset (Fin k)) (i : Fin s) (hJ : E.IsZeroSubsum x J) :
    (E.eqAt i).IsZeroSubsum x J := by
  rw [ExpEquation.isZeroSubsum_iff]
  exact (ExpSystem.isZeroSubsum_iff E x J).mp hJ i

/-- Every cluster structure `𝒥` of a solution `x` admits a compatible block structure `ℬ i` for
every individual equation `E.eqAt i`, with every block `I ∈ ℬ i` contained in some cluster
`J ∈ 𝒥` (`main.tex:1003–1008`). -/
theorem exists_compatible_blockStructure {s k : ℕ} {E : ExpSystem s k} {x : Fin k → ℤ}
    {𝒥 : Finset (Finset (Fin k))} (h𝒥 : E.IsClusterStructure x 𝒥) :
    ∃ ℬ : Fin s → Finset (Finset (Fin k)),
      (∀ i : Fin s, (E.eqAt i).IsBlockStructure x (ℬ i)) ∧
      (∀ i : Fin s, ∀ I ∈ ℬ i, ∃ J ∈ 𝒥, I ⊆ J) := by
  classical
  have hsingle : ∀ i : Fin s, ∃ ℬi : Finset (Finset (Fin k)),
      (E.eqAt i).IsBlockStructure x ℬi ∧ (∀ I ∈ ℬi, ∃ J ∈ 𝒥, I ⊆ J) := fun i ↦ by
    let decomp : Finset (Fin k) → Finset (Finset (Fin k)) := fun J ↦
      if hJ : J ∈ 𝒥 then
        Classical.choose (exists_blockDecomp_of_isZeroSubsum (E.eqAt i) x J
          (eqAt_isZeroSubsum E x J i (h𝒥.1 J hJ).2.1))
      else ∅
    have hdecomp_spec : ∀ J (hJ : J ∈ 𝒥),
        (∀ I ∈ decomp J, (E.eqAt i).IsBlock x I) ∧
        (decomp J : Set (Finset (Fin k))).PairwiseDisjoint id ∧
        (decomp J).biUnion id = J := fun J hJ ↦ by
      have hspec := Classical.choose_spec (exists_blockDecomp_of_isZeroSubsum (E.eqAt i) x J
        (eqAt_isZeroSubsum E x J i (h𝒥.1 J hJ).2.1))
      dsimp only [decomp]; split_ifs; exact hspec
    refine ⟨𝒥.biUnion decomp, (ExpEquation.isBlockStructure_iff (E.eqAt i) x _).mpr ⟨?_, ?_, ?_⟩,
      fun I hI ↦ ?_⟩
    · intro I hI
      obtain ⟨J, hJ, hIJ⟩ := Finset.mem_biUnion.mp hI
      exact (hdecomp_spec J hJ).1 I hIJ
    · intro I₁ hI₁ I₂ hI₂ hne
      obtain ⟨J₁, hJ₁, hI₁J₁⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hI₁)
      obtain ⟨J₂, hJ₂, hI₂J₂⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hI₂)
      by_cases hJeq : J₁ = J₂
      · subst hJeq
        exact (hdecomp_spec J₁ hJ₁).2.1 hI₁J₁ hI₂J₂ hne
      · have hsub1 : I₁ ⊆ J₁ := (hdecomp_spec J₁ hJ₁).2.2 ▸ Finset.subset_biUnion_of_mem id hI₁J₁
        have hsub2 : I₂ ⊆ J₂ := (hdecomp_spec J₂ hJ₂).2.2 ▸ Finset.subset_biUnion_of_mem id hI₂J₂
        exact (h𝒥.2.1 hJ₁ hJ₂ hJeq).mono hsub1 hsub2
    · ext j; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      obtain ⟨J, hJ, hjJ⟩ := Finset.mem_biUnion.mp (h𝒥.2.2.symm ▸ Finset.mem_univ j)
      rw [← (hdecomp_spec J hJ).2.2] at hjJ
      obtain ⟨I, hIJ, hjI⟩ := Finset.mem_biUnion.mp hjJ
      exact ⟨I, ⟨J, hJ, hIJ⟩, hjI⟩
    · obtain ⟨J, hJ, hIJ⟩ := Finset.mem_biUnion.mp hI
      exact ⟨J, hJ, (hdecomp_spec J hJ).2.2 ▸ Finset.subset_biUnion_of_mem id hIJ⟩
  refine ⟨fun i ↦ Classical.choose (hsingle i),
    fun i ↦ (Classical.choose_spec (hsingle i)).1,
    fun i ↦ (Classical.choose_spec (hsingle i)).2⟩

/-- **Lemma 4.3 (`le:non-separable-blocks`)**: if `ℬ` is compatible with cluster structure `𝒥`,
then for every cluster `J ∈ 𝒥`, the collection `{x_I | I ∈ ℬ i, I ⊆ J}` is non-separable. -/
theorem non_separable_blocks {s k : ℕ} {E : ExpSystem s k} {x : Fin k → ℤ}
    {𝒥 : Finset (Finset (Fin k))} {ℬ : Fin s → Finset (Finset (Fin k))}
    (h𝒥 : E.IsClusterStructure x 𝒥)
    (hℬ : ∀ i : Fin s, (E.eqAt i).IsBlockStructure x (ℬ i))
    (hcompat : ∀ i : Fin s, ∀ I ∈ ℬ i, ∃ J' ∈ 𝒥, I ⊆ J')
    {J : Finset (Fin k)} (hJ : J ∈ 𝒥) :
    IsNonSeparable
      ((Finset.univ : Finset (Fin s)).sigma fun i ↦ (ℬ i).filter (· ⊆ J))
      (fun p ↦ blockSet x p.2)
      (fun p hp ↦ (((hℬ p.1).1 p.2
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1).1).image x) := by
  classical
  let S : Finset (Σ _ : Fin s, Finset (Fin k)) :=
    (Finset.univ : Finset (Fin s)).sigma fun i ↦ (ℬ i).filter (· ⊆ J)
  let A : (Σ _ : Fin s, Finset (Fin k)) → Finset ℤ := fun p ↦ blockSet x p.2
  let hA : ∀ p ∈ S, (A p).Nonempty := fun p hp ↦
    (((hℬ p.1).1 p.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1).1).image x
  let U : Set ℝ := ⋃ (p : Σ _ : Fin s, Finset (Fin k)) (hp : p ∈ S),
    Set.Icc (((A p).min' (hA p hp) : ℤ) : ℝ) (((A p).max' (hA p hp) : ℤ) : ℝ)
  by_contra hnot
  have hnot_ord : ¬ Set.OrdConnected U := fun hU ↦ hnot ((isNonSeparable_iff S A hA).mpr hU)
  rw [Set.ordConnected_iff] at hnot_ord
  push Not at hnot_ord
  obtain ⟨a, haU, b, hbU, _, hnot_sub⟩ := hnot_ord
  obtain ⟨c, hcIcc, hcU⟩ := Set.not_subset.mp hnot_sub
  have hc_not_Icc : ∀ p (hp : p ∈ S),
      c < (((A p).min' (hA p hp) : ℤ) : ℝ) ∨ (((A p).max' (hA p hp) : ℤ) : ℝ) < c :=
    fun p hp ↦ by
      by_contra! hle
      exact hcU (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, hle⟩⟩)
  let J₁ : Finset (Fin k) := J.filter (fun j ↦ (x j : ℝ) < c)
  have hJ₁_ne : J₁.Nonempty := by
    obtain ⟨pa, hpa1⟩ := Set.mem_iUnion.mp haU
    obtain ⟨hpa, ha_Icc⟩ := Set.mem_iUnion.mp hpa1
    have hpa_sub : pa.2 ⊆ J := (Finset.mem_filter.mp (Finset.mem_sigma.mp hpa).2).2
    have hpa_ne : pa.2.Nonempty :=
      ((hℬ pa.1).1 pa.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp hpa).2).1).1
    obtain ⟨ja, hja⟩ := hpa_ne
    have hM_lt : (((A pa).max' (hA pa hpa) : ℤ) : ℝ) < c := by
      rcases hc_not_Icc pa hpa with hlt | hgt
      · exfalso; have : (((A pa).min' (hA pa hpa) : ℤ) : ℝ) ≤ a := ha_Icc.1; linarith [hcIcc.1]
      · exact hgt
    have hxja_le : (x ja : ℝ) ≤ (((A pa).max' (hA pa hpa) : ℤ) : ℝ) := by
      exact_mod_cast Finset.le_max' (A pa) (x ja) (Finset.mem_image_of_mem x hja)
    exact ⟨ja, Finset.mem_filter.mpr ⟨hpa_sub hja, lt_of_le_of_lt hxja_le hM_lt⟩⟩
  have hJ₁_ssub : J₁ ⊂ J := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ J, fun heq ↦ ?_⟩
    obtain ⟨pb, hpb1⟩ := Set.mem_iUnion.mp hbU
    obtain ⟨hpb, hb_Icc⟩ := Set.mem_iUnion.mp hpb1
    have hpb_sub : pb.2 ⊆ J := (Finset.mem_filter.mp (Finset.mem_sigma.mp hpb).2).2
    have hpb_ne : pb.2.Nonempty :=
      ((hℬ pb.1).1 pb.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp hpb).2).1).1
    obtain ⟨jb, hjb⟩ := hpb_ne
    have hm_gt : c < (((A pb).min' (hA pb hpb) : ℤ) : ℝ) := by
      rcases hc_not_Icc pb hpb with hlt | hgt
      · exact hlt
      · exfalso; have : b ≤ (((A pb).max' (hA pb hpb) : ℤ) : ℝ) := hb_Icc.2; linarith [hcIcc.2]
    have hle_xjb : (((A pb).min' (hA pb hpb) : ℤ) : ℝ) ≤ (x jb : ℝ) := by
      exact_mod_cast Finset.min'_le (A pb) (x jb) (Finset.mem_image_of_mem x hjb)
    have hjb_J₁ : jb ∈ J₁ := heq.symm ▸ hpb_sub hjb
    have hlt_c := (Finset.mem_filter.mp hjb_J₁).2
    linarith
  have hJ₁_zero : E.IsZeroSubsum x J₁ := by
    rw [ExpSystem.isZeroSubsum_iff]; intro i
    let ℱ : Finset (Finset (Fin k)) := (ℬ i).filter (fun I ↦ I ⊆ J ∧ ∀ j ∈ I, (x j : ℝ) < c)
    have hℱ_uni : ℱ.biUnion id = J₁ := by
      ext j; constructor
      · intro hj
        obtain ⟨I, hIℱ, hjI⟩ := Finset.mem_biUnion.mp hj
        obtain ⟨_, hIJ, hxc⟩ := Finset.mem_filter.mp hIℱ
        exact Finset.mem_filter.mpr ⟨hIJ hjI, hxc j hjI⟩
      · intro hj
        obtain ⟨hjJ, hxj_lt⟩ := Finset.mem_filter.mp hj
        obtain ⟨I, hIℬ, hjI⟩ :=
          Finset.mem_biUnion.mp ((hℬ i).2.2.symm ▸ Finset.mem_univ j)
        obtain ⟨J', hJ', hIJ'⟩ := hcompat i I hIℬ
        have hJeq : J' = J := by
          by_contra hne
          exact Finset.disjoint_left.mp (h𝒥.2.1 hJ' hJ hne) (hIJ' hjI) hjJ
        have hIJ : I ⊆ J := hJeq ▸ hIJ'
        have hpS : (⟨i, I⟩ : Σ _ : Fin s, Finset (Fin k)) ∈ S :=
          Finset.mem_sigma.mpr ⟨Finset.mem_univ i, Finset.mem_filter.mpr ⟨hIℬ, hIJ⟩⟩
        have hM_lt : (((A ⟨i, I⟩).max' (hA ⟨i, I⟩ hpS) : ℤ) : ℝ) < c := by
          rcases hc_not_Icc ⟨i, I⟩ hpS with hlt | hgt
          · exfalso
            have hm_le : (((A ⟨i, I⟩).min' (hA ⟨i, I⟩ hpS) : ℤ) : ℝ) ≤ (x j : ℝ) := by
              exact_mod_cast Finset.min'_le (A ⟨i, I⟩) (x j) (Finset.mem_image_of_mem x hjI)
            linarith
          · exact hgt
        have hall_lt : ∀ j' ∈ I, (x j' : ℝ) < c := fun j' hj' ↦ by
          have hle : (x j' : ℝ) ≤ (((A ⟨i, I⟩).max' (hA ⟨i, I⟩ hpS) : ℤ) : ℝ) := by
            exact_mod_cast Finset.le_max' (A ⟨i, I⟩) (x j') (Finset.mem_image_of_mem x hj')
          exact lt_of_le_of_lt hle hM_lt
        exact Finset.mem_biUnion.mpr
          ⟨I, Finset.mem_filter.mpr ⟨hIℬ, hIJ, hall_lt⟩, hjI⟩
    rw [← hℱ_uni, Finset.sum_biUnion (fun I₁ hI₁ I₂ hI₂ hne ↦
      (hℬ i).2.1 (Finset.mem_filter.mp hI₁).1 (Finset.mem_filter.mp hI₂).1 hne)]
    exact Finset.sum_eq_zero fun I hI ↦
      ((hℬ i).1 I (Finset.mem_filter.mp hI).1).2.1
  exact (h𝒥.1 J hJ).2.2 J₁ hJ₁_ne hJ₁_ssub hJ₁_zero

/-! ### Section 4.1–4.2: System Span Bounds (`pr:cluster-length-bound`, `co:mspan-poly`) and
`NP`-Certificate (`th:Semenov-NP2`) -/

private lemma cluster_blockSpan_le_mul_sup_eqAt {s k : ℕ} {E : ExpSystem s k}
    (hHom : E.IsHomogeneous) (hPure : E.IsPureNonROU) {x : Fin k → ℤ} (hx : E.IsSolution x)
    {J : Finset (Fin k)} (hJ : J.Nonempty) (hCluster : E.IsCluster x J) :
    blockSpan x J hJ ≤ s * k * (Finset.univ.sup fun i : Fin s ↦ maxSpanEq (E.eqAt i)) := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hj₀_ex : ∃ j₀, j₀ ∈ J := hJ
    obtain ⟨j₀, hj₀⟩ := hj₀_ex
    have hsing_z : E.IsZeroSubsum x {j₀} := fun i ↦ i.elim0
    have hsing_eq : ({j₀} : Finset (Fin k)) = J := by
      by_contra hne
      have hssub : ({j₀} : Finset (Fin k)) ⊂ J :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hj₀, hne⟩
      exact hCluster.2.2 {j₀} (Finset.singleton_nonempty j₀) hssub hsing_z
    have hset : blockSet x J = {x j₀} := by rw [← hsing_eq, blockSet_def, Finset.image_singleton]
    have hmax : (blockSet x J).max' (hJ.image x) = x j₀ := by
      refine le_antisymm (Finset.max'_le _ _ _ fun v hv ↦ ?_) (Finset.le_max' _ _ ?_)
      · rw [hset, Finset.mem_singleton] at hv; exact hv.le
      · rw [hset]; exact Finset.mem_singleton_self _
    have hmin : (blockSet x J).min' (hJ.image x) = x j₀ := by
      refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.le_min' _ _ _ fun v hv ↦ ?_)
      · rw [hset]; exact Finset.mem_singleton_self _
      · rw [hset, Finset.mem_singleton] at hv; exact hv.ge
    rw [blockSpan_def, hmax, hmin, sub_self, Int.toNat_zero]
    exact Nat.zero_le _
  · have huniv_z : E.IsZeroSubsum x Finset.univ := by
      rw [ExpSystem.isZeroSubsum_iff]; intro i
      have hxi := (ExpSystem.isSolution_iff E x).mp hx i
      rwa [ExpSystem.rhsCoeff_eq_zero_of_isHomogeneous hHom i] at hxi
    have hsdiff_z : E.IsZeroSubsum x (Finset.univ \ J) :=
      isSysZeroSubsum_sdiff (Finset.subset_univ J) huniv_z hCluster.2.1
    obtain ⟨𝒥', h𝒥'_cl, h𝒥'_disj, h𝒥'_uni⟩ :=
      exists_clusterDecomp_of_isZeroSubsum E x (Finset.univ \ J) hsdiff_z
    let 𝒥 : Finset (Finset (Fin k)) := insert J 𝒥'
    have h𝒥 : E.IsClusterStructure x 𝒥 := by
      refine (ExpSystem.isClusterStructure_iff E x 𝒥).mpr ⟨fun J' hJ' ↦ ?_, ?_, ?_⟩
      · rcases Finset.mem_insert.mp hJ' with rfl | hJ''
        · exact hCluster
        · exact h𝒥'_cl J' hJ''
      · rw [Finset.coe_insert]
        refine h𝒥'_disj.insert fun J' hJ' _ ↦ disjoint_sdiff_self_right.mono_right
          (h𝒥'_uni ▸ Finset.subset_biUnion_of_mem id hJ')
      · rw [Finset.biUnion_insert, id_eq, h𝒥'_uni,
          Finset.union_sdiff_of_subset (Finset.subset_univ J)]
    obtain ⟨ℬ, hℬ, hcompat⟩ := exists_compatible_blockStructure h𝒥
    have hJ_mem : J ∈ 𝒥 := Finset.mem_insert_self J 𝒥'
    let S : Finset (Σ _ : Fin s, Finset (Fin k)) :=
      (Finset.univ : Finset (Fin s)).sigma fun i ↦ (ℬ i).filter (· ⊆ J)
    let A : (Σ _ : Fin s, Finset (Fin k)) → Finset ℤ := fun p ↦ blockSet x p.2
    let hA : ∀ p ∈ S, (A p).Nonempty := fun p hp ↦
      (((hℬ p.1).1 p.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1).1).image x
    let i₀ : Fin s := ⟨0, hs⟩
    have hS_ne : S.Nonempty := by
      obtain ⟨j₀, hj₀⟩ := hJ
      obtain ⟨I₀, hI₀ℬ, hj₀I₀⟩ :=
        Finset.mem_biUnion.mp ((hℬ i₀).2.2.symm ▸ Finset.mem_univ j₀)
      obtain ⟨J', hJ', hI₀J'⟩ := hcompat i₀ I₀ hI₀ℬ
      have hJeq : J' = J := by
        by_contra hne
        exact Finset.disjoint_left.mp (h𝒥.2.1 hJ' hJ_mem hne) (hI₀J' hj₀I₀) hj₀
      exact ⟨⟨i₀, I₀⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_univ i₀, Finset.mem_filter.mpr ⟨hI₀ℬ, hJeq ▸ hI₀J'⟩⟩⟩
    have hNS := non_separable_blocks h𝒥 hℬ hcompat hJ_mem
    have hlen := non_separable_length S A hS_ne hA hNS
    have hbiU_eq : S.biUnion A = blockSet x J := by
      ext v
      simp only [S, A, blockSet_def, Finset.mem_biUnion, Finset.mem_sigma, Finset.mem_univ,
        true_and, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨i, I⟩, ⟨_, hIJ⟩, j, hjI, rfl⟩
        exact ⟨j, hIJ hjI, rfl⟩
      · rintro ⟨j, hjJ, rfl⟩
        obtain ⟨I, hIℬ, hjI⟩ :=
          Finset.mem_biUnion.mp ((hℬ i₀).2.2.symm ▸ Finset.mem_univ j)
        obtain ⟨J', hJ', hIJ'⟩ := hcompat i₀ I hIℬ
        have hJeq : J' = J := by
          by_contra hne
          exact Finset.disjoint_left.mp (h𝒥.2.1 hJ' hJ_mem hne) (hIJ' hjI) hjJ
        exact ⟨⟨i₀, I⟩, ⟨hIℬ, hJeq ▸ hIJ'⟩, j, hjI, rfl⟩
    have hmax_eq : (S.biUnion A).max' (hS_ne.biUnion hA) = (blockSet x J).max' (hJ.image x) := by
      congr 1
    have hmin_eq : (S.biUnion A).min' (hS_ne.biUnion hA) = (blockSet x J).min' (hJ.image x) := by
      congr 1
    let Msup : ℕ := Finset.univ.sup fun i : Fin s ↦ maxSpanEq (E.eqAt i)
    have hterm_le : ∀ p ∈ S.attach,
        ((A p.1).max' (hA p.1 p.2) - (A p.1).min' (hA p.1 p.2)) ≤ (Msup : ℤ) := by
      intro p _
      have hp_mem := Finset.mem_filter.mp (Finset.mem_sigma.mp p.2).2
      have hI_ne : p.1.2.Nonempty := ((hℬ p.1.1).1 p.1.2 hp_mem.1).1
      have hspan_z : ((blockSpan x p.1.2 hI_ne : ℕ) : ℤ) =
          (A p.1).max' (hA p.1 p.2) - (A p.1).min' (hA p.1 p.2) := by
        rw [blockSpan_def]
        exact Int.toNat_of_nonneg (sub_nonneg.mpr
          (Finset.min'_le _ _ (Finset.max'_mem _ (hA p.1 p.2))))
      have hspan_le : blockSpan x p.1.2 hI_ne ≤ maxSpanEq (E.eqAt p.1.1) := by
        rw [maxSpanEq_def]
        exact le_csSup (bddAbove_maxSpanEq_set (E.eqAt p.1.1) (fun _ ↦ hHom p.1.1)
          (hPure p.1.1)) ⟨x, p.1.2, hI_ne, fun _ ↦ hx p.1.1, (hℬ p.1.1).1 p.1.2 hp_mem.1, rfl⟩
      have hsup_le : maxSpanEq (E.eqAt p.1.1) ≤ Msup :=
        Finset.le_sup (f := fun i : Fin s ↦ maxSpanEq (E.eqAt i)) (Finset.mem_univ p.1.1)
      exact hspan_z ▸ by exact_mod_cast hspan_le.trans hsup_le
    have hsum_le : (∑ p ∈ S.attach, ((A p.1).max' (hA p.1 p.2) - (A p.1).min' (hA p.1 p.2))) ≤
        (S.card : ℤ) * (Msup : ℤ) := by
      calc (∑ p ∈ S.attach, ((A p.1).max' (hA p.1 p.2) - (A p.1).min' (hA p.1 p.2)))
          ≤ ∑ _p ∈ S.attach, (Msup : ℤ) := Finset.sum_le_sum hterm_le
        _ = (S.card : ℤ) * (Msup : ℤ) := by simp [Finset.card_attach]
    have hS_card : S.card ≤ s * k := by
      have hℬ_card : ∀ i : Fin s, (ℬ i).card ≤ k := fun i ↦ by
        calc (ℬ i).card
            = ∑ _I ∈ ℬ i, 1 := by simp
          _ ≤ ∑ I ∈ ℬ i, I.card :=
              Finset.sum_le_sum fun I hI ↦ Finset.card_pos.mpr ((hℬ i).1 I hI).1
          _ = ((ℬ i).biUnion id).card :=
              (Finset.card_biUnion (fun I₁ hI₁ I₂ hI₂ hne ↦ (hℬ i).2.1 hI₁ hI₂ hne)).symm
          _ = k := by rw [(hℬ i).2.2, Finset.card_fin]
      calc S.card
          = ∑ i : Fin s, ((ℬ i).filter (· ⊆ J)).card := by
              dsimp only [S]; exact Finset.card_sigma _ _
        _ ≤ ∑ i : Fin s, (ℬ i).card :=
            Finset.sum_le_sum fun i _ ↦ Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ ∑ _i : Fin s, k := Finset.sum_le_sum fun i _ ↦ hℬ_card i
        _ = s * k := by simp
    have hspan_le_z : ((blockSpan x J hJ : ℕ) : ℤ) ≤
        ((s * k * Msup : ℕ) : ℤ) := by
      have hsp : ((blockSpan x J hJ : ℕ) : ℤ) =
          (blockSet x J).max' (hJ.image x) - (blockSet x J).min' (hJ.image x) := by
        rw [blockSpan_def]
        exact Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.min'_le _ _ (Finset.max'_mem _ _)))
      have hmul_le : (S.card : ℤ) * (Msup : ℤ) ≤ ((s * k * Msup : ℕ) : ℤ) := by
        push_cast
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card) (Int.natCast_nonneg _)
      linarith
    exact Int.ofNat_le.mp hspan_le_z

/-- The set of cluster spans defining `maxSpanSys E` is bounded above in `ℕ` whenever `E` is
homogeneous and pure non-root-of-unity. -/
theorem bddAbove_maxSpanSys_set {s k : ℕ} (E : ExpSystem s k) (hHom : E.IsHomogeneous)
    (hPure : E.IsPureNonROU) :
    BddAbove {n : ℕ | ∃ (x : Fin k → ℤ) (J : Finset (Fin k)) (hJ : J.Nonempty),
      E.IsSolution x ∧ E.IsCluster x J ∧ blockSpan x J hJ = n} := by
  refine ⟨s * k * (Finset.univ.sup fun i : Fin s ↦ maxSpanEq (E.eqAt i)), ?_⟩
  rintro n ⟨x, J, hJ, hx, hCluster, rfl⟩
  exact cluster_blockSpan_le_mul_sup_eqAt hHom hPure hx hJ hCluster

/-- **Proposition 4.4 (`pr:cluster-length-bound`)**: for any homogeneous pure non-root-of-unity
system `E : ExpSystem s k`, `maxSpanSys E ≤ s * k * sup_{i : Fin s} maxSpanEq (E.eqAt i)`. -/
theorem maxSpanSys_le_mul_sup_eqAt {s k : ℕ} (E : ExpSystem s k) (hHom : E.IsHomogeneous)
    (hPure : E.IsPureNonROU) :
    maxSpanSys E ≤ s * k * (Finset.univ.sup fun i : Fin s ↦ maxSpanEq (E.eqAt i)) := by
  rw [maxSpanSys_def]
  rcases Set.eq_empty_or_nonempty {n : ℕ | ∃ (x : Fin k → ℤ) (J : Finset (Fin k)) (hJ : J.Nonempty),
      E.IsSolution x ∧ E.IsCluster x J ∧ blockSpan x J hJ = n} with hEmp | hNe
  · rw [hEmp, csSup_empty]; exact Nat.zero_le _
  · refine csSup_le hNe ?_
    rintro n ⟨x, J, hJ, hx, hCluster, rfl⟩
    exact cluster_blockSpan_le_mul_sup_eqAt hHom hPure hx hJ hCluster

private lemma sys_eqs_le_uniformSize {s k : ℕ} (E : ExpSystem s k) :
    (s : ℝ) ≤ uniformSize E := by
  rw [uniformSize_def]
  have hfb := zero_le_fixedBaseSize E
  have hbp : (s : ℝ) ≤ ∑ i : Fin s, basePolyBitSize (E.base i) := by
    calc (s : ℝ) = ∑ _i : Fin s, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin s, basePolyBitSize (E.base i) := Finset.sum_le_sum fun i _ ↦ by
          have h1 : (1 : ℝ) ≤ ((minpoly ℚ (E.base i)).natDegree : ℝ) := by
            exact_mod_cast E.one_le_baseDeg i
          exact h1.trans (natDegree_lt_basePolyBitSize (E.base i)).le
  linarith

private lemma sys_vars_le_uniformSize {s k : ℕ} (hs : 1 ≤ s) (E : ExpSystem s k) :
    (k : ℝ) ≤ uniformSize E := by
  let i₀ : Fin s := ⟨0, hs⟩
  have h0 : 0 ≤ ∑ i : Fin s, basePolyBitSize (E.base i) :=
    Finset.sum_nonneg fun i _ ↦
      le_trans (Nat.cast_nonneg _) (natDegree_lt_basePolyBitSize (E.base i)).le
  let G : Fin s → ℝ := fun i ↦
    (∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.lhsCoord i j h)) +
      ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h)
  have hG_nn : ∀ i : Fin s, 0 ≤ G i := fun i ↦ add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      le_trans zero_le_one (one_le_ratBitSize _))
    (Finset.sum_nonneg fun _ _ ↦ le_trans zero_le_one (one_le_ratBitSize _))
  have hl : (k : ℝ) ≤ ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i₀)).natDegree,
      ratBitSize (E.lhsCoord i₀ j h) := by
    calc (k : ℝ) = ∑ _j : Fin k, (1 : ℝ) := by simp
      _ ≤ ∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i₀)).natDegree,
            ratBitSize (E.lhsCoord i₀ j h) := Finset.sum_le_sum fun j _ ↦ by
          have hle1 : (1 : ℝ) ≤ ratBitSize
              (E.lhsCoord i₀ j ⟨0, E.one_le_baseDeg i₀⟩) := one_le_ratBitSize _
          exact hle1.trans (Finset.single_le_sum
            (f := fun h : Fin (minpoly ℚ (E.base i₀)).natDegree ↦
              ratBitSize (E.lhsCoord i₀ j h))
            (fun h _ ↦ le_trans zero_le_one (one_le_ratBitSize _))
            (Finset.mem_univ (⟨0, E.one_le_baseDeg i₀⟩ :
              Fin (minpoly ℚ (E.base i₀)).natDegree)))
  have hr : 0 ≤ ∑ h : Fin (minpoly ℚ (E.base i₀)).natDegree, ratBitSize (E.rhsCoord i₀ h) :=
    Finset.sum_nonneg fun _ _ ↦ le_trans zero_le_one (one_le_ratBitSize _)
  have hk_G : (k : ℝ) ≤ G i₀ := by dsimp only [G]; linarith
  have hG_fb : G i₀ ≤ fixedBaseSize E := by
    rw [fixedBaseSize_def]
    exact Finset.single_le_sum (f := G) (fun i _ ↦ hG_nn i) (Finset.mem_univ i₀)
  linarith [uniformSize_def E]

private lemma fixedBaseSize_eqAt_eq {s k : ℕ} (E : ExpSystem s k) (i : Fin s) :
    fixedBaseSize (E.eqAt i) =
      (∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
        ratBitSize (E.lhsCoord i j h)) +
        ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h) := by
  rw [fixedBaseSize_def, Fin.sum_univ_one]
  rfl

private lemma sum_basePolyBitSize_eqAt {s k : ℕ} (E : ExpSystem s k) (i : Fin s) :
    ∑ r : Fin 1, basePolyBitSize ((E.eqAt i).base r) = basePolyBitSize (E.base i) := by
  rw [Fin.sum_univ_one]
  rfl

private lemma uniformSize_eqAt_le {s k : ℕ} (E : ExpSystem s k) (i : Fin s) :
    uniformSize (E.eqAt i) ≤ uniformSize E := by
  rw [uniformSize_def, uniformSize_def]
  let G : Fin s → ℝ := fun i' ↦
    (∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i')).natDegree, ratBitSize (E.lhsCoord i' j h)) +
      ∑ h : Fin (minpoly ℚ (E.base i')).natDegree, ratBitSize (E.rhsCoord i' h)
  have hG_nn : ∀ i' : Fin s, 0 ≤ G i' := fun i' ↦ add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      le_trans zero_le_one (one_le_ratBitSize _))
    (Finset.sum_nonneg fun _ _ ↦ le_trans zero_le_one (one_le_ratBitSize _))
  have hfb : fixedBaseSize (E.eqAt i) ≤ fixedBaseSize E := by
    rw [fixedBaseSize_eqAt_eq, fixedBaseSize_def]
    exact Finset.single_le_sum (f := G) (fun i' _ ↦ hG_nn i') (Finset.mem_univ i)
  have hbp : ∑ r : Fin 1, basePolyBitSize ((E.eqAt i).base r) ≤
      ∑ i' : Fin s, basePolyBitSize (E.base i') := by
    rw [sum_basePolyBitSize_eqAt]
    exact Finset.single_le_sum (f := fun i' : Fin s ↦ basePolyBitSize (E.base i'))
      (fun i' _ ↦ le_trans (Nat.cast_nonneg _) (natDegree_lt_basePolyBitSize (E.base i')).le)
      (Finset.mem_univ i)
  linarith

/-- **Corollary 4.5 (`co:mspan-poly`, general coefficients)**: universal polynomial bound
`maxSpanSys E ≤ C * (uniformSize E + 1) ^ 10` for all homogeneous pure non-root-of-unity
systems. -/
theorem maxSpanSys_le_poly_uniformSize :
    ∃ C : ℝ, 0 < C ∧
      ∀ {s k : ℕ} (E : ExpSystem s k), E.IsHomogeneous → E.IsPureNonROU →
        (maxSpanSys E : ℝ) ≤ C * (uniformSize E + 1) ^ 10 := by
  obtain ⟨C₀, hC₀, hbound⟩ := maxSpanEq_le_uniformSize_pow_eight
  refine ⟨C₀, hC₀, fun {s k} E hHom hPure ↦ ?_⟩
  have hu_nn : 0 ≤ uniformSize E := by
    have := sys_eqs_le_uniformSize E
    linarith [Nat.cast_nonneg (α := ℝ) s]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hm0 : maxSpanSys E = 0 := by
      simpa using maxSpanSys_le_mul_sup_eqAt E hHom hPure
    rw [hm0, Nat.cast_zero]
    positivity
  · have huniv_ne : (Finset.univ : Finset (Fin s)).Nonempty :=
      ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    let Msup : ℕ := Finset.univ.sup fun i : Fin s ↦ maxSpanEq (E.eqAt i)
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin s)) huniv_ne
        (fun i : Fin s ↦ maxSpanEq (E.eqAt i))
    have hsup_le : (Msup : ℝ) ≤ C₀ * (uniformSize E + 1) ^ 8 := by
      rw [show Msup = maxSpanEq (E.eqAt i₀) from hi₀]
      have h1 := hbound (E.eqAt i₀) (fun _ ↦ hHom i₀) (hPure i₀)
      have hu_eqAt : 0 ≤ uniformSize (E.eqAt i₀) + 1 := by
        linarith [fixedBaseSize_add_two_le_uniformSize (E.eqAt i₀) 0,
          zero_le_fixedBaseSize (E.eqAt i₀)]
      have hsz : uniformSize (E.eqAt i₀) + 1 ≤ uniformSize E + 1 := by
        linarith [uniformSize_eqAt_le E i₀]
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_eqAt hsz 8) hC₀.le)
    have hs_le : (s : ℝ) ≤ uniformSize E + 1 := by linarith [sys_eqs_le_uniformSize E]
    have hk_le : (k : ℝ) ≤ uniformSize E + 1 := by linarith [sys_vars_le_uniformSize hs E]
    have hsys_le : (maxSpanSys E : ℝ) ≤ (s : ℝ) * (k : ℝ) * (Msup : ℝ) := by
      exact_mod_cast maxSpanSys_le_mul_sup_eqAt E hHom hPure
    calc (maxSpanSys E : ℝ)
        ≤ (s : ℝ) * (k : ℝ) * (Msup : ℝ) := hsys_le
      _ ≤ (uniformSize E + 1) * (uniformSize E + 1) * (C₀ * (uniformSize E + 1) ^ 8) := by
          refine mul_le_mul (mul_le_mul hs_le hk_le (Nat.cast_nonneg _) (by linarith)) hsup_le
            (Nat.cast_nonneg _) (by positivity)
      _ = C₀ * (uniformSize E + 1) ^ 10 := by ring

/-- **Corollary 4.5 (`co:mspan-poly`, integer coefficients)**: universal polynomial bound
`maxSpanSys E ≤ C * (uniformSize E + 1) ^ 6` for homogeneous pure non-root-of-unity systems with
integer coefficients. -/
theorem maxSpanSys_le_poly_uniformSize_of_hasIntCoeffs :
    ∃ C : ℝ, 0 < C ∧
      ∀ {s k : ℕ} (E : ExpSystem s k), E.IsHomogeneous → E.IsPureNonROU →
        E.HasIntCoeffs → (maxSpanSys E : ℝ) ≤ C * (uniformSize E + 1) ^ 6 := by
  obtain ⟨C₀, hC₀, hbound⟩ := maxSpanEq_le_uniformSize_pow_four_of_hasIntCoeffs
  refine ⟨C₀, hC₀, fun {s k} E hHom hPure hInt ↦ ?_⟩
  have hu_nn : 0 ≤ uniformSize E := by
    have := sys_eqs_le_uniformSize E
    linarith [Nat.cast_nonneg (α := ℝ) s]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hm0 : maxSpanSys E = 0 := by
      simpa using maxSpanSys_le_mul_sup_eqAt E hHom hPure
    rw [hm0, Nat.cast_zero]
    positivity
  · have huniv_ne : (Finset.univ : Finset (Fin s)).Nonempty :=
      ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    let Msup : ℕ := Finset.univ.sup fun i : Fin s ↦ maxSpanEq (E.eqAt i)
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin s)) huniv_ne
        (fun i : Fin s ↦ maxSpanEq (E.eqAt i))
    have hInt_eqAt : (E.eqAt i₀).HasIntCoeffs :=
      ⟨fun _ j h ↦ hInt.1 i₀ j h, fun _ h ↦ hInt.2 i₀ h⟩
    have hsup_le : (Msup : ℝ) ≤ C₀ * (uniformSize E + 1) ^ 4 := by
      rw [show Msup = maxSpanEq (E.eqAt i₀) from hi₀]
      have h1 := hbound (E.eqAt i₀) (fun _ ↦ hHom i₀) (hPure i₀) hInt_eqAt
      have hu_eqAt : 0 ≤ uniformSize (E.eqAt i₀) + 1 := by
        linarith [fixedBaseSize_add_two_le_uniformSize (E.eqAt i₀) 0,
          zero_le_fixedBaseSize (E.eqAt i₀)]
      have hsz : uniformSize (E.eqAt i₀) + 1 ≤ uniformSize E + 1 := by
        linarith [uniformSize_eqAt_le E i₀]
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_eqAt hsz 4) hC₀.le)
    have hs_le : (s : ℝ) ≤ uniformSize E + 1 := by linarith [sys_eqs_le_uniformSize E]
    have hk_le : (k : ℝ) ≤ uniformSize E + 1 := by linarith [sys_vars_le_uniformSize hs E]
    have hsys_le : (maxSpanSys E : ℝ) ≤ (s : ℝ) * (k : ℝ) * (Msup : ℝ) := by
      exact_mod_cast maxSpanSys_le_mul_sup_eqAt E hHom hPure
    calc (maxSpanSys E : ℝ)
        ≤ (s : ℝ) * (k : ℝ) * (Msup : ℝ) := hsys_le
      _ ≤ (uniformSize E + 1) * (uniformSize E + 1) * (C₀ * (uniformSize E + 1) ^ 4) := by
          refine mul_le_mul (mul_le_mul hs_le hk_le (Nat.cast_nonneg _) (by linarith)) hsup_le
            (Nat.cast_nonneg _) (by positivity)
      _ = C₀ * (uniformSize E + 1) ^ 6 := by ring

/-- **Theorem 4.6 (`th:Semenov-NP2`)**: if a homogeneous pure non-root-of-unity system `E` has a
solution, then it admits a nonnegative solution `x` bounded by `0 ≤ x j ≤ maxSpanSys E`. -/
theorem exists_bounded_solution_of_isPureNonROU {s k : ℕ} {E : ExpSystem s k}
    (hHom : E.IsHomogeneous) (hPure : E.IsPureNonROU) (hHas : E.HasSolution) :
    ∃ x : Fin k → ℤ, E.IsSolution x ∧ ∀ j : Fin k, 0 ≤ x j ∧ x j ≤ (maxSpanSys E : ℤ) := by
  obtain ⟨x₀, hx₀⟩ := hHas
  obtain ⟨𝒥, h𝒥⟩ := exists_isClusterStructure_of_isSolution hHom hx₀
  classical
  let β : Finset (Fin k) → ℤ := fun J ↦
    if hJ : J ∈ 𝒥 then -((blockSet x₀ J).min' ((h𝒥.1 J hJ).1.image x₀)) else 0
  let x : Fin k → ℤ := fun j ↦ x₀ j + ∑ J ∈ 𝒥, β J * blockDelta J j
  refine ⟨x, isSolution_add_sum_clusterDelta hHom h𝒥 β, fun j ↦ ?_⟩
  obtain ⟨J, hJ, hjJ⟩ := Finset.mem_biUnion.mp (h𝒥.2.2.symm ▸ Finset.mem_univ j)
  have hsum := sys_sum_mul_blockDelta_eq h𝒥.2.1 β hJ hjJ
  have hβJ : β J = -((blockSet x₀ J).min' ((h𝒥.1 J hJ).1.image x₀)) := by
    dsimp only [β]; split_ifs; rfl
  have hx_eq : x j = x₀ j - (blockSet x₀ J).min' ((h𝒥.1 J hJ).1.image x₀) := by
    dsimp only [x]; rw [hsum, hβJ, ← sub_eq_add_neg]
  have hmem : x₀ j ∈ blockSet x₀ J := Finset.mem_image_of_mem x₀ hjJ
  have hmin_le : (blockSet x₀ J).min' ((h𝒥.1 J hJ).1.image x₀) ≤ x₀ j := Finset.min'_le _ _ hmem
  have hle_max : x₀ j ≤ (blockSet x₀ J).max' ((h𝒥.1 J hJ).1.image x₀) := Finset.le_max' _ _ hmem
  have hspan_le : blockSpan x₀ J (h𝒥.1 J hJ).1 ≤ maxSpanSys E := by
    rw [maxSpanSys_def]
    exact le_csSup (bddAbove_maxSpanSys_set E hHom hPure)
      ⟨x₀, J, (h𝒥.1 J hJ).1, hx₀, h𝒥.1 J hJ, rfl⟩
  have hsp : ((blockSpan x₀ J (h𝒥.1 J hJ).1 : ℕ) : ℤ) =
      (blockSet x₀ J).max' ((h𝒥.1 J hJ).1.image x₀) -
        (blockSet x₀ J).min' ((h𝒥.1 J hJ).1.image x₀) := by
    rw [blockSpan_def]; exact Int.toNat_of_nonneg (sub_nonneg.mpr (le_trans hmin_le hle_max))
  have hle_z : (blockSpan x₀ J (h𝒥.1 J hJ).1 : ℤ) ≤ (maxSpanSys E : ℤ) := by
    exact_mod_cast hspan_le
  rw [hx_eq]; exact ⟨sub_nonneg.mpr hmin_le, by omega⟩

end Papers.arxiv_2210_00086
