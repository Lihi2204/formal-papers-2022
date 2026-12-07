module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Grover, Sushil Singla,
   "Subdifferential set of the joint numerical radius of a tuple of matrices", arXiv:2201.03055v2,
   https://arxiv.org/abs/2201.03055, DOI: https://doi.org/10.1080/03081087.2022.2119194.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space

import Papers.arxiv_2201_03055.OperatorNormOrthogonality
import Papers.arxiv_2201_03055.SpectralOrthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hilbert-Space Extensions: Arbitrary-Subspace Orthogonality and Operator-Tuple Parallelism

Formalizes the remaining Hilbert-space claims of Grover and Singla,
*Subdifferential set of the joint numerical radius of a tuple of matrices* (`arXiv:2201.03055v2`,
`Subdifferential_of_the_joint_numerical_radius.tex`):

1. **Arbitrary-subspace Hilbert-space orthogonality (`exists_orthog_witness_of_normAttaining`)**:
   removes the finite-dimensionality assumption on `𝒲 ≤ ℋ →L[ℂ] 𝒦` from the unnumbered Section 2
   prose result (lines 261 & 265), obtaining `1 ≤ h ≤ dim(ℋ₁)` orthonormal norm-attaining
   witnesses in `ℋ₁` (and `h ≤ dim(ℋ)` when `ℋ` is finite-dimensional via
   `exists_orthog_witness_of_normAttaining_finrank`).
2. **Infinite-dimensional Remark 2 counterexample and sharp sequence characterization**:
   - `exists_opTupleParallel_no_single_unit_vector` and `exists_bhHdParallel_no_single_unit_vector`
     disprove the literal trailing claim of Section 3 Remark 2 (line 277) on `ℓ²(ℕ)`: in infinite
     dimensions, norm parallelism in `ℬ(ℋ, ℋ^d)` does **not** imply the existence of a single
     attaining unit vector `x ∈ ℋ`.
   - `isOpTupleJointNumericalRadiusParallel_iff_tendsto_seq` and
     `isJointNumericalRadiusParallelBHHd_iff_tendsto_seq` prove the sharp sequence-of-unit-vectors
     characterization for arbitrary nontrivial complex Hilbert spaces (matching the paper's
     commented-out Section 3 theorem and Mehrazin–Amyari–Zamani Theorem 2.2).
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2201_03055

/-! ### Arbitrary-Subspace Hilbert-Space Orthogonality (Section 2, lines 261 & 265) -/

section ArbitrarySubspaceOrthogonality

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) (g : ι → α → β) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have h_eq : (fun a ↦ ∑ j ∈ insert i s, g j a) = fun a ↦ g i a + ∑ j ∈ s, g j a := by
      ext a; exact Finset.sum_insert hi
    rw [h_eq]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- **Unnumbered Section 2 Hilbert-space subspace orthogonality result for arbitrary subspaces
`𝒲`** (`Subdifferential_of_the_joint_numerical_radius.tex`, Section 2, lines 261 & 265):
let `ℋ, 𝒦` be complex Hilbert spaces, `A : ℋ →L[ℂ] 𝒦`, and `ℋ₁ ≤ ℋ` a finite-dimensional
subspace such that `{x ∈ ℋ : ‖x‖ = 1 ∧ ‖A x‖ = ‖A‖} = {x ∈ ℋ : x ∈ ℋ₁ ∧ ‖x‖ = 1}` and
`‖A|_{ℋ₁ᗮ}‖ < ‖A‖`. Then for **any** subspace `𝒲 ≤ ℋ →L[ℂ] 𝒦` (not necessarily
finite-dimensional), `‖A + B‖ ≥ ‖A‖` for all `B ∈ 𝒲` if and only if there exist
`1 ≤ h ≤ dim(ℋ₁)` orthonormal norm-attaining vectors `x₁, …, x_h ∈ ℋ₁` and positive scalars
`t₁, …, t_h > 0` with `∑ i, t_i = 1` such that `∑ i, t_i ⟪A x_i, B x_i⟫ = 0` for all `B ∈ 𝒲`. -/
theorem exists_orthog_witness_of_normAttaining
    {ℋ 𝒦 : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
    (A : ℋ →L[ℂ] 𝒦) (ℋ₁ : Submodule ℂ ℋ) [FiniteDimensional ℂ ℋ₁]
    (hAtt : {x : ℋ | ‖x‖ = 1 ∧ ‖A x‖ = ‖A‖} = {x : ℋ | x ∈ ℋ₁ ∧ ‖x‖ = 1})
    (hOrtho : ‖A.comp ℋ₁ᗮ.subtypeL‖ < ‖A‖)
    (𝒲 : Submodule ℂ (ℋ →L[ℂ] 𝒦)) :
    (∀ B ∈ 𝒲, ‖A‖ ≤ ‖A + B‖) ↔
      ∃ (h : ℕ) (x : Fin h → ℋ) (t : Fin h → ℝ),
        1 ≤ h ∧ h ≤ Module.finrank ℂ ℋ₁ ∧
        Orthonormal ℂ x ∧
        (∀ i : Fin h, x i ∈ ℋ₁ ∧ ‖x i‖ = 1 ∧ ‖A (x i)‖ = ‖A‖) ∧
        (∀ i : Fin h, 0 < t i) ∧
        (∑ i : Fin h, t i) = 1 ∧
        ∀ B ∈ 𝒲, ∑ i : Fin h, (t i : ℂ) * ⟪A (x i), B (x i)⟫_ℂ = 0 := by
  have hA_pos : 0 < ‖A‖ := lt_of_le_of_lt (norm_nonneg _) hOrtho
  constructor
  · intro hmin
    let S₁ : Set ↥ℋ₁ := Metric.sphere (0 : ↥ℋ₁) 1
    have hS₁_ne : S₁.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hH1_bot : ℋ₁ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro z hz
        by_contra hzne
        have hzn : ‖(⟨z, hz⟩ : ↥ℋ₁)‖ ≠ 0 := norm_ne_zero_iff.mpr (Subtype.coe_ne_coe.mp hzne)
        have hmem : (‖(⟨z, hz⟩ : ↥ℋ₁)‖⁻¹ : ℂ) • (⟨z, hz⟩ : ↥ℋ₁) ∈ S₁ := by
          simp only [S₁, mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
            Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hzn]
        rw [hemp] at hmem
        exact Set.notMem_empty _ hmem
      have hH1_orth : ℋ₁ᗮ = ⊤ := by rw [hH1_bot, Submodule.bot_orthogonal_eq_top]
      have hA_le : ‖A‖ ≤ ‖A.comp ℋ₁ᗮ.subtypeL‖ :=
        ContinuousLinearMap.opNorm_le_bound A (norm_nonneg _) fun x ↦
          (A.comp ℋ₁ᗮ.subtypeL).le_opNorm ⟨x, by rw [hH1_orth]; trivial⟩
      linarith
    let n₁ : ℕ := Module.finrank ℂ ↥ℋ₁
    have hn₁_pos : 0 < n₁ := by
      obtain ⟨z₀, hz₀⟩ := hS₁_ne
      have hz0_ne : z₀ ≠ 0 := by
        intro h0
        simp [S₁, h0] at hz₀
      have hnt : Nontrivial ↥ℋ₁ := ⟨⟨z₀, 0, hz0_ne⟩⟩
      exact Module.finrank_pos
    let Δ : Set (Fin n₁ → ℝ) := {q | (∀ j : Fin n₁, 0 ≤ q j) ∧ ∑ j : Fin n₁, q j = 1}
    have hΔ_closed : IsClosed Δ := by
      change IsClosed ({q : Fin n₁ → ℝ | ∀ j : Fin n₁, 0 ≤ q j} ∩
        {q : Fin n₁ → ℝ | ∑ j : Fin n₁, q j = 1})
      refine IsClosed.inter ?_ ?_
      · rw [Set.ofPred_forall]
        exact isClosed_iInter fun j : Fin n₁ ↦
          isClosed_le (continuous_const : Continuous fun _ : Fin n₁ → ℝ ↦ (0 : ℝ))
            (continuous_apply j)
      · exact isClosed_eq (continuous_sum_finset Finset.univ
          (fun (j : Fin n₁) (q : Fin n₁ → ℝ) ↦ q j) fun j _ ↦ continuous_apply j)
          continuous_const
    have hΔ_sub : Δ ⊆ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := fun q hq j _ ↦
      ⟨hq.1 j, (Finset.single_le_sum (fun i _ ↦ hq.1 i) (Finset.mem_univ j)).trans_eq hq.2⟩
    have hΔ_comp : IsCompact Δ :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
    let P : Set ((Fin n₁ → ↥ℋ₁) × (Fin n₁ → ℝ)) :=
      (Set.pi Set.univ fun _ ↦ S₁) ×ˢ Δ
    have hP_comp : IsCompact P :=
      (isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : ↥ℋ₁) 1).prod hΔ_comp
    let K : ↥𝒲 → Set ((Fin n₁ → ↥ℋ₁) × (Fin n₁ → ℝ)) := fun B ↦
      {p | ∑ j : Fin n₁, (p.2 j : ℂ) * ⟪A (p.1 j : ℋ), B.1 (p.1 j : ℋ)⟫_ℂ = 0}
    have hK_closed (B : ↥𝒲) : IsClosed (K B) := by
      refine isClosed_eq ?_ continuous_const
      refine continuous_sum_finset Finset.univ _ fun j _ ↦ ?_
      have h2 : Continuous fun p : (Fin n₁ → ↥ℋ₁) × (Fin n₁ → ℝ) ↦ (p.2 j : ℂ) :=
        Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd)
      have h1 : Continuous fun p : (Fin n₁ → ↥ℋ₁) × (Fin n₁ → ℝ) ↦ (p.1 j : ℋ) :=
        continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)
      exact h2.mul ((A.continuous.comp h1).inner (B.1.continuous.comp h1))
    have hInter_ne : (P ∩ ⋂ B : ↥𝒲, K B).Nonempty := by
      classical
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨F, hF⟩ := hP_comp.elim_finite_subfamily_closed K hK_closed
        (Set.disjoint_iff_inter_eq_empty.mpr hemp)
      let 𝒲₀ : Submodule ℂ (ℋ →L[ℂ] 𝒦) :=
        Submodule.span ℂ (F.image Subtype.val : Set (ℋ →L[ℂ] 𝒦))
      have h𝒲₀_le : 𝒲₀ ≤ 𝒲 := by
        refine Submodule.span_le.mpr ?_
        rintro B hB
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hB
        obtain ⟨B', -, rfl⟩ := hB
        exact B'.2
      have : FiniteDimensional ℂ 𝒲₀ :=
        FiniteDimensional.span_of_finite ℂ (F.image Subtype.val).finite_toSet
      have hmin₀ : ∀ B ∈ 𝒲₀, ‖A‖ ≤ ‖A + B‖ := fun B hB ↦ hmin B (h𝒲₀_le hB)
      obtain ⟨h, x, t, hh1, _, hh_n₁, _, hx_prop, ht_pos, ht_sum, horth₀⟩ :=
        (exists_orthog_witness_of_finiteDim_normAttaining A ℋ₁ hAtt hOrtho 𝒲₀).mp hmin₀
      obtain ⟨z₀, hz₀⟩ := hS₁_ne
      let z : Fin n₁ → ↥ℋ₁ := fun j ↦
        if hj : (j : ℕ) < h then ⟨x ⟨j, hj⟩, (hx_prop ⟨j, hj⟩).1⟩ else z₀
      let t' : Fin n₁ → ℝ := fun j ↦
        if hj : (j : ℕ) < h then t ⟨j, hj⟩ else 0
      have hz_mem : z ∈ Set.pi Set.univ fun _ ↦ S₁ := by
        intro j _
        dsimp only [z]
        split_ifs with hj
        · exact mem_sphere_zero_iff_norm.mpr (hx_prop ⟨j, hj⟩).2.1
        · exact hz₀
      have ht'_nonneg : ∀ j : Fin n₁, 0 ≤ t' j := fun j ↦ by
        dsimp only [t']
        split_ifs with hj
        · exact (ht_pos ⟨j, hj⟩).le
        · exact le_rfl
      have hsum_pad {β : Type} [AddCommMonoid β] (f : Fin n₁ → β)
          (hf : ∀ j : Fin n₁, ¬ (j : ℕ) < h → f j = 0) :
          ∑ j : Fin n₁, f j = ∑ i : Fin h, f (Fin.castLE hh_n₁ i) := by
        let emb : Fin h ↪ Fin n₁ := ⟨Fin.castLE hh_n₁, Fin.castLE_injective hh_n₁⟩
        have hsub : (Finset.univ : Finset (Fin h)).map emb ⊆ Finset.univ := Finset.subset_univ _
        have hzero : ∀ j ∈ (Finset.univ : Finset (Fin n₁)),
            j ∉ (Finset.univ : Finset (Fin h)).map emb → f j = 0 := by
          intro j _ hj
          apply hf j
          intro hlt
          exact hj (Finset.mem_map.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, rfl⟩)
        rw [← Finset.sum_subset hsub hzero, Finset.sum_map]
        rfl
      have ht'_sum : ∑ j : Fin n₁, t' j = 1 := by
        rw [hsum_pad t' (fun j hj ↦ by simp [t', hj])]
        calc
          ∑ i : Fin h, t' (Fin.castLE hh_n₁ i) = ∑ i : Fin h, t i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [t', Fin.castLE, i.isLt]
          _ = 1 := ht_sum
      have hp_mem : (z, t') ∈ P ∩ ⋂ B ∈ F, K B := by
        refine ⟨⟨hz_mem, ht'_nonneg, ht'_sum⟩, ?_⟩
        simp only [Set.mem_iInter]
        intro B hBF
        change ∑ j : Fin n₁, (t' j : ℂ) * ⟪A (z j : ℋ), B.1 (z j : ℋ)⟫_ℂ = 0
        rw [hsum_pad _ (fun j hj ↦ by simp [t', hj])]
        have hB_mem : B.1 ∈ 𝒲₀ := Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨B, hBF, rfl⟩))
        calc
          ∑ i : Fin h, (t' (Fin.castLE hh_n₁ i) : ℂ) *
              ⟪A (z (Fin.castLE hh_n₁ i) : ℋ), B.1 (z (Fin.castLE hh_n₁ i) : ℋ)⟫_ℂ =
              ∑ i : Fin h, (t i : ℂ) * ⟪A (x i), B.1 (x i)⟫_ℂ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [z, t', Fin.castLE, i.isLt]
          _ = 0 := horth₀ B.1 hB_mem
      rw [Set.disjoint_iff_inter_eq_empty.mp hF] at hp_mem
      exact Set.notMem_empty _ hp_mem
    obtain ⟨⟨z, t'⟩, ⟨hz_mem, ht'_nonneg, ht'_sum⟩, hK_all⟩ := hInter_ne
    let posIdx : Finset (Fin n₁) := Finset.univ.filter (fun j : Fin n₁ ↦ 0 < t' j)
    let h₀ : ℕ := posIdx.card
    have hh₀_pos : 1 ≤ h₀ := by
      rw [Nat.succ_le_iff, Finset.card_pos]
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hzero : ∀ j : Fin n₁, t' j = 0 := fun j ↦ by
        have hj : j ∉ posIdx := hemp ▸ Finset.notMem_empty j
        simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        exact le_antisymm hj (ht'_nonneg j)
      have hsum0 : (∑ j : Fin n₁, t' j) = 0 := Finset.sum_eq_zero fun j _ ↦ hzero j
      linarith
    let iso := posIdx.orderIsoOfFin rfl
    let x₀ : Fin h₀ → ℋ := fun i ↦ ((z (iso i).1 : ↥ℋ₁) : ℋ)
    let t₀ : Fin h₀ → ℝ := fun i ↦ t' (iso i).1
    have hx₀_mem : ∀ i : Fin h₀, x₀ i ∈ ℋ₁ := fun i ↦ (z (iso i).1).2
    have hx₀_norm : ∀ i : Fin h₀, ‖x₀ i‖ = 1 := fun i ↦
      mem_sphere_zero_iff_norm.mp (hz_mem (iso i).1 (Set.mem_univ _))
    have ht₀_pos : ∀ i : Fin h₀, 0 < t₀ i := fun i ↦ (Finset.mem_filter.mp (iso i).2).2
    have ht₀_sum : (∑ i : Fin h₀, t₀ i) = 1 := by
      have h1 : (∑ i : Fin h₀, t₀ i) = ∑ j ∈ posIdx, t' j := by
        rw [← Finset.sum_coe_sort posIdx]
        exact Fintype.sum_equiv iso.toEquiv _ _ (fun i ↦ rfl)
      rw [h1, Finset.sum_filter]
      calc
        ∑ j : Fin n₁, (if 0 < t' j then t' j else 0) = ∑ j : Fin n₁, t' j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hj
          · rfl
          · rw [not_lt] at hj
            exact (le_antisymm hj (ht'_nonneg j)).symm
        _ = 1 := ht'_sum
    obtain ⟨m, u, s, hm1, _, hm_le_H1, hu_orth, hu_mem, hs_pos, hs_sum, hpair⟩ :=
      exists_orthonormal_combo_of_unit_combo ℋ₁ h₀ x₀ t₀ hh₀_pos hx₀_mem hx₀_norm ht₀_pos ht₀_sum
    refine ⟨m, u, s, hm1, hm_le_H1, hu_orth, ?_, hs_pos, hs_sum, ?_⟩
    · intro j
      have huAtt : u j ∈ {x : ℋ | x ∈ ℋ₁ ∧ ‖x‖ = 1} := ⟨hu_mem j, hu_orth.1 j⟩
      rw [← hAtt] at huAtt
      exact ⟨hu_mem j, hu_orth.1 j, huAtt.2⟩
    · intro B hB
      rw [hpair A B]
      have hKB : (z, t') ∈ K ⟨B, hB⟩ := (Set.mem_iInter.mp hK_all) ⟨B, hB⟩
      change ∑ j : Fin n₁, (t' j : ℂ) * ⟪A (z j : ℋ), B (z j : ℋ)⟫_ℂ = 0 at hKB
      have hpos_eq :
          ∑ i : Fin h₀, (t₀ i : ℂ) * ⟪A (x₀ i), B (x₀ i)⟫_ℂ =
            ∑ j ∈ posIdx, (t' j : ℂ) * ⟪A (z j : ℋ), B (z j : ℋ)⟫_ℂ := by
        rw [← Finset.sum_coe_sort posIdx]
        exact Fintype.sum_equiv iso.toEquiv _ _ (fun i ↦ rfl)
      rw [hpos_eq, Finset.sum_filter]
      have hfull_eq :
          (∑ j : Fin n₁, if 0 < t' j then (t' j : ℂ) * ⟪A (z j : ℋ), B (z j : ℋ)⟫_ℂ else 0) =
            ∑ j : Fin n₁, (t' j : ℂ) * ⟪A (z j : ℋ), B (z j : ℋ)⟫_ℂ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · rfl
        · rw [not_lt] at hj
          have h0 : t' j = 0 := le_antisymm hj (ht'_nonneg j)
          simp [h0]
      rw [hfull_eq]
      exact hKB
  · rintro ⟨h, x, t, _, _, _, hx_prop, ht_pos, ht_sum, horth⟩ B hB
    have hsq : ‖A‖ ^ 2 ≤ ‖A‖ * ‖A + B‖ := by
      have horth_re : ∑ i : Fin h, t i * (⟪A (x i), B (x i)⟫_ℂ).re = 0 := by
        have hre := congr_arg Complex.re (horth B hB)
        rw [Complex.zero_re, Complex.re_sum] at hre
        refine Eq.trans ?_ hre
        refine Finset.sum_congr rfl fun i _ ↦ by simp
      calc
        ‖A‖ ^ 2 = ∑ i : Fin h, t i * ‖A‖ ^ 2 := by rw [← Finset.sum_mul, ht_sum, one_mul]
        _ = ∑ i : Fin h, t i * (⟪A (x i), A (x i)⟫_ℂ).re := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ) (A (x i)), (hx_prop i).2.2]
        _ = ∑ i : Fin h, t i * (⟪A (x i), A (x i)⟫_ℂ).re +
            ∑ i : Fin h, t i * (⟪A (x i), B (x i)⟫_ℂ).re := by rw [horth_re, add_zero]
        _ = ∑ i : Fin h, t i * (⟪A (x i), (A + B) (x i)⟫_ℂ).re := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [add_apply, inner_add_right, Complex.add_re]; ring
        _ ≤ ∑ i : Fin h, t i * (‖A‖ * ‖A + B‖) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (ht_pos i).le
          calc
            (⟪A (x i), (A + B) (x i)⟫_ℂ).re ≤ ‖⟪A (x i), (A + B) (x i)⟫_ℂ‖ :=
              Complex.re_le_norm _
            _ ≤ ‖A (x i)‖ * ‖(A + B) (x i)‖ := norm_inner_le_norm _ _
            _ ≤ ‖A‖ * (‖A + B‖ * ‖x i‖) := by
              rw [(hx_prop i).2.2]
              exact mul_le_mul_of_nonneg_left ((A + B).le_opNorm (x i)) (norm_nonneg A)
            _ = ‖A‖ * ‖A + B‖ := by rw [(hx_prop i).2.1, mul_one]
        _ = ‖A‖ * ‖A + B‖ := by rw [← Finset.sum_mul, ht_sum, one_mul]
    rw [sq] at hsq
    exact le_of_mul_le_mul_left hsq hA_pos

/-- Corollary of `exists_orthog_witness_of_normAttaining` when `ℋ` itself is finite-dimensional:
`h ≤ Module.finrank ℂ ℋ` (Section 2, line 265: "`dim(ℋ)` is also a bound on `h`"). -/
theorem exists_orthog_witness_of_normAttaining_finrank
    {ℋ 𝒦 : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [FiniteDimensional ℂ ℋ]
    [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
    (A : ℋ →L[ℂ] 𝒦) (ℋ₁ : Submodule ℂ ℋ)
    (hAtt : {x : ℋ | ‖x‖ = 1 ∧ ‖A x‖ = ‖A‖} = {x : ℋ | x ∈ ℋ₁ ∧ ‖x‖ = 1})
    (hOrtho : ‖A.comp ℋ₁ᗮ.subtypeL‖ < ‖A‖)
    (𝒲 : Submodule ℂ (ℋ →L[ℂ] 𝒦)) :
    (∀ B ∈ 𝒲, ‖A‖ ≤ ‖A + B‖) ↔
      ∃ (h : ℕ) (x : Fin h → ℋ) (t : Fin h → ℝ),
        1 ≤ h ∧ h ≤ Module.finrank ℂ ℋ ∧
        Orthonormal ℂ x ∧
        (∀ i : Fin h, x i ∈ ℋ₁ ∧ ‖x i‖ = 1 ∧ ‖A (x i)‖ = ‖A‖) ∧
        (∀ i : Fin h, 0 < t i) ∧
        (∑ i : Fin h, t i) = 1 ∧
        ∀ B ∈ 𝒲, ∑ i : Fin h, (t i : ℂ) * ⟪A (x i), B (x i)⟫_ℂ = 0 := by
  have hiff := exists_orthog_witness_of_normAttaining A ℋ₁ hAtt hOrtho 𝒲
  constructor
  · intro hmin
    obtain ⟨h, x, t, hh1, hh_H1, horth, hx_prop, ht_pos, ht_sum, hW⟩ := hiff.mp hmin
    exact ⟨h, x, t, hh1, hh_H1.trans (Submodule.finrank_le ℋ₁), horth, hx_prop, ht_pos, ht_sum, hW⟩
  · rintro ⟨h, x, t, hh1, _, horth, hx_prop, ht_pos, ht_sum, hW⟩
    let y : Fin h → ↥ℋ₁ := fun i ↦ ⟨x i, (hx_prop i).1⟩
    have hy_orth : Orthonormal ℂ y := ⟨fun i ↦ horth.1 i, fun {i j} hij ↦ horth.2 hij⟩
    have hh_H1 : h ≤ Module.finrank ℂ ↥ℋ₁ := by
      simpa using hy_orth.linearIndependent.fintype_card_le_finrank
    exact hiff.mpr ⟨h, x, t, hh1, hh_H1, horth, hx_prop, ht_pos, ht_sum, hW⟩

end ArbitrarySubspaceOrthogonality

/-! ### Section 3, Remark 2: Hilbert-Space Operator Tuples `ℬ(ℋ, ℋ^d)` -/

section HilbertSpaceRemark2

/-- The joint numerical radius `ω(A)` of a `d`-tuple `A : Fin d → (ℋ →L[ℂ] ℋ)` of bounded linear
operators on a complex inner product space `ℋ`, defined as
`sup_{‖x‖ = 1} (∑ k, |⟪x, A_k x⟫|²)^{1/2}`. -/
@[expose] def opTupleJointNumericalRadius {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {d : ℕ} (A : Fin d → (ℋ →L[ℂ] ℋ)) : ℝ :=
  sSup {r : ℝ | ∃ x : ℋ, ‖x‖ = 1 ∧
    r = Real.sqrt (∑ k : Fin d, ‖⟪x, A k x⟫_ℂ‖ ^ 2)}

/-- Unfolding lemma for `opTupleJointNumericalRadius`. -/
theorem opTupleJointNumericalRadius_def {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {d : ℕ} (A : Fin d → (ℋ →L[ℂ] ℋ)) :
    opTupleJointNumericalRadius A =
      sSup {r : ℝ | ∃ x : ℋ, ‖x‖ = 1 ∧
        r = Real.sqrt (∑ k : Fin d, ‖⟪x, A k x⟫_ℂ‖ ^ 2)} :=
  rfl

private def opQuadVec {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] {d : ℕ}
    (A : Fin d → (ℋ →L[ℂ] ℋ)) (x : ℋ) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun k : Fin d ↦ ⟪x, A k x⟫_ℂ)

private lemma norm_opQuadVec {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] {d : ℕ}
    (A : Fin d → (ℋ →L[ℂ] ℋ)) (x : ℋ) :
    ‖opQuadVec A x‖ = Real.sqrt (∑ k : Fin d, ‖⟪x, A k x⟫_ℂ‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [opQuadVec]

private lemma bddAbove_opTupleJointNumericalRadius_set {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {d : ℕ} (A : Fin d → (ℋ →L[ℂ] ℋ)) :
    BddAbove {r : ℝ | ∃ x : ℋ, ‖x‖ = 1 ∧
      r = Real.sqrt (∑ k : Fin d, ‖⟪x, A k x⟫_ℂ‖ ^ 2)} := by
  refine ⟨Real.sqrt (∑ k : Fin d, ‖A k‖ ^ 2), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
  have h1 : ‖⟪x, A k x⟫_ℂ‖ ≤ ‖A k‖ := by
    calc
      ‖⟪x, A k x⟫_ℂ‖ ≤ ‖x‖ * ‖A k x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖A k‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((A k).le_opNorm x) (norm_nonneg x)
      _ = ‖A k‖ := by rw [hx]; ring
  exact sq_le_sq' (by linarith [norm_nonneg ⟪x, A k x⟫_ℂ, norm_nonneg (A k)]) h1

private lemma sqrt_sum_norm_inner_sq_le_opTupleJointNumericalRadius
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] {d : ℕ}
    (A : Fin d → (ℋ →L[ℂ] ℋ)) {x : ℋ} (hx : ‖x‖ = 1) :
    Real.sqrt (∑ k : Fin d, ‖⟪x, A k x⟫_ℂ‖ ^ 2) ≤ opTupleJointNumericalRadius A :=
  le_csSup (bddAbove_opTupleJointNumericalRadius_set A) ⟨x, hx, rfl⟩

/-- `opTupleJointNumericalRadius` is nonnegative. -/
theorem opTupleJointNumericalRadius_nonneg {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {d : ℕ} (A : Fin d → (ℋ →L[ℂ] ℋ)) :
    0 ≤ opTupleJointNumericalRadius A :=
  Real.sSup_nonneg (by rintro _ ⟨_, -, rfl⟩; exact Real.sqrt_nonneg _)

/-- For `0 ≤ c`, `opTupleJointNumericalRadius A ≤ c` iff `(∑ k, ‖⟪x, A k x⟫‖²)^{1/2} ≤ c`
for all unit vectors `x`. -/
theorem opTupleJointNumericalRadius_le_iff {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {d : ℕ} {A : Fin d → (ℋ →L[ℂ] ℋ)} {c : ℝ} (hc : 0 ≤ c) :
    opTupleJointNumericalRadius A ≤ c ↔
      ∀ x : ℋ, ‖x‖ = 1 → Real.sqrt (∑ k : Fin d, ‖⟪x, A k x⟫_ℂ‖ ^ 2) ≤ c := by
  refine ⟨fun h x hx ↦ (sqrt_sum_norm_inner_sq_le_opTupleJointNumericalRadius A hx).trans h,
    fun h ↦ Real.sSup_le ?_ hc⟩
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- Complex scalar homogeneity of `opTupleJointNumericalRadius`. -/
theorem opTupleJointNumericalRadius_smul {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {d : ℕ} (c : ℂ) (A : Fin d → (ℋ →L[ℂ] ℋ)) :
    opTupleJointNumericalRadius (c • A) = ‖c‖ * opTupleJointNumericalRadius A := by
  have hle : ∀ (a : ℂ) (B : Fin d → (ℋ →L[ℂ] ℋ)),
      opTupleJointNumericalRadius (a • B) ≤ ‖a‖ * opTupleJointNumericalRadius B := by
    intro a B
    rw [opTupleJointNumericalRadius_le_iff
      (mul_nonneg (norm_nonneg a) (opTupleJointNumericalRadius_nonneg B))]
    intro x hx
    have hq : opQuadVec (a • B) x = a • opQuadVec B x := by
      ext k; simp [opQuadVec, inner_smul_right]
    rw [← norm_opQuadVec, hq, norm_smul, norm_opQuadVec]
    exact mul_le_mul_of_nonneg_left
      (sqrt_sum_norm_inner_sq_le_opTupleJointNumericalRadius B hx) (norm_nonneg a)
  refine le_antisymm (hle c A) ?_
  by_cases hc : c = 0
  · simp only [hc, zero_smul, norm_zero, zero_mul]
    exact opTupleJointNumericalRadius_nonneg 0
  · have hinv := hle c⁻¹ (c • A)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- Subadditivity of `opTupleJointNumericalRadius`. -/
theorem opTupleJointNumericalRadius_add_le {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {d : ℕ} (A B : Fin d → (ℋ →L[ℂ] ℋ)) :
    opTupleJointNumericalRadius (A + B) ≤
      opTupleJointNumericalRadius A + opTupleJointNumericalRadius B := by
  rw [opTupleJointNumericalRadius_le_iff
    (add_nonneg (opTupleJointNumericalRadius_nonneg A) (opTupleJointNumericalRadius_nonneg B))]
  intro x hx
  have hq : opQuadVec (A + B) x = opQuadVec A x + opQuadVec B x := by
    ext k; simp [opQuadVec, inner_add_right]
  rw [← norm_opQuadVec, hq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_opQuadVec, norm_opQuadVec]
  exact add_le_add (sqrt_sum_norm_inner_sq_le_opTupleJointNumericalRadius A hx)
    (sqrt_sum_norm_inner_sq_le_opTupleJointNumericalRadius B hx)

/-- Norm parallelism in `(Fin d → (ℋ →L[ℂ] ℋ), opTupleJointNumericalRadius)`: there exists
`λ : ℂ` with `‖λ‖ = 1` such that `ω(A + λ • B) = ω(A) + ω(B)`. -/
@[expose] def IsOpTupleJointNumericalRadiusParallel {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {d : ℕ} (A B : Fin d → (ℋ →L[ℂ] ℋ)) : Prop :=
  ∃ lam : ℂ, ‖lam‖ = 1 ∧
    opTupleJointNumericalRadius (A + lam • B) =
      opTupleJointNumericalRadius A + opTupleJointNumericalRadius B

/-- Unfolding lemma for `IsOpTupleJointNumericalRadiusParallel`. -/
theorem isOpTupleJointNumericalRadiusParallel_def {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {d : ℕ} (A B : Fin d → (ℋ →L[ℂ] ℋ)) :
    IsOpTupleJointNumericalRadiusParallel A B ↔
      ∃ lam : ℂ, ‖lam‖ = 1 ∧
        opTupleJointNumericalRadius (A + lam • B) =
          opTupleJointNumericalRadius A + opTupleJointNumericalRadius B :=
  Iff.rfl

/-- Sharp sequence characterization of norm parallelism in `(Fin d → (ℋ →L[ℂ] ℋ), ω)` for any
nontrivial complex inner product space `ℋ` (`Subdifferential_of_the_joint_numerical_radius.tex`,
Section 3, commented-out theorem on line 286, repairing the trailing sentence of Remark 2 on
line 277): `A` is norm parallel to `B` if and only if there exists a sequence of unit vectors
`x : ℕ → ℋ` such that `‖∑ k, conj ⟪x_m, B_k x_m⟫ ⟪x_m, A_k x_m⟫‖ → ω(A) ω(B)`. -/
theorem isOpTupleJointNumericalRadiusParallel_iff_tendsto_seq
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [Nontrivial ℋ]
    {d : ℕ} (A B : Fin d → (ℋ →L[ℂ] ℋ)) :
    IsOpTupleJointNumericalRadiusParallel A B ↔
      ∃ x : ℕ → ℋ, (∀ m : ℕ, ‖x m‖ = 1) ∧
        Filter.Tendsto
          (fun m : ℕ ↦ ‖∑ k : Fin d, star ⟪x m, B k (x m)⟫_ℂ * ⟪x m, A k (x m)⟫_ℂ‖)
          Filter.atTop
          (nhds (opTupleJointNumericalRadius A * opTupleJointNumericalRadius B)) := by
  have hexUnit : ∃ x₀ : ℋ, ‖x₀‖ = 1 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : ℋ)
    refine ⟨(‖v‖⁻¹ : ℂ) • v, ?_⟩
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hinner_quad (lam : ℂ) (x : ℋ) :
      ⟪opQuadVec A x, lam • opQuadVec B x⟫_ℂ =
        lam * star (∑ k : Fin d, star ⟪x, B k x⟫_ℂ * ⟪x, A k x⟫_ℂ) := by
    rw [PiLp.inner_apply, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [opQuadVec, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply',
      starRingEnd_apply, star_mul, star_star]
    ring
  have hre_inner (u v : EuclideanSpace ℂ (Fin d)) : ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
  constructor
  · rintro ⟨lam, hlam, hpar⟩
    by_cases hsum0 : opTupleJointNumericalRadius (A + lam • B) = 0
    · obtain ⟨x₀, hx₀⟩ := hexUnit
      have hωA0 : opTupleJointNumericalRadius A = 0 := by
        linarith [opTupleJointNumericalRadius_nonneg A, opTupleJointNumericalRadius_nonneg B]
      have h_le :
          ‖∑ k : Fin d, star ⟪x₀, B k x₀⟫_ℂ * ⟪x₀, A k x₀⟫_ℂ‖ ≤ 0 := by
        have h1 := hinner_quad lam x₀
        have h2 : ‖⟪opQuadVec A x₀, lam • opQuadVec B x₀⟫_ℂ‖ ≤
            ‖opQuadVec A x₀‖ * ‖lam • opQuadVec B x₀‖ :=
          norm_inner_le_norm _ _
        have hA_le : ‖opQuadVec A x₀‖ ≤ 0 := by
          rw [norm_opQuadVec, ← hωA0]
          exact sqrt_sum_norm_inner_sq_le_opTupleJointNumericalRadius A hx₀
        have hzero : ‖opQuadVec A x₀‖ = 0 := le_antisymm hA_le (norm_nonneg _)
        rw [h1, norm_mul, hlam, one_mul, norm_star, hzero, zero_mul] at h2
        exact h2
      have hzero_val : ‖∑ k : Fin d, star ⟪x₀, B k x₀⟫_ℂ * ⟪x₀, A k x₀⟫_ℂ‖ = 0 :=
        le_antisymm h_le (norm_nonneg _)
      refine ⟨fun _ ↦ x₀, fun _ ↦ hx₀, ?_⟩
      rw [hωA0, zero_mul]
      simp only [hzero_val]
      exact tendsto_const_nhds
    · have hsum_pos : 0 < opTupleJointNumericalRadius (A + lam • B) :=
        lt_of_le_of_ne (opTupleJointNumericalRadius_nonneg _) (Ne.symm hsum0)
      have hchoose : ∀ m : ℕ, ∃ xm : ℋ, ‖xm‖ = 1 ∧
          opTupleJointNumericalRadius (A + lam • B) - 1 / ((m : ℝ) + 1) <
            Real.sqrt (∑ k : Fin d, ‖⟪xm, (A + lam • B) k xm⟫_ℂ‖ ^ 2) := by
        intro m
        have hlt : opTupleJointNumericalRadius (A + lam • B) - 1 / ((m : ℝ) + 1) <
            opTupleJointNumericalRadius (A + lam • B) := by
          linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
        have hne : {r : ℝ | ∃ x : ℋ, ‖x‖ = 1 ∧
            r = Real.sqrt (∑ k : Fin d, ‖⟪x, (A + lam • B) k x⟫_ℂ‖ ^ 2)}.Nonempty := by
          obtain ⟨x₀, hx₀⟩ := hexUnit
          exact ⟨_, x₀, hx₀, rfl⟩
        obtain ⟨r, ⟨xm, hxm, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hlt
        exact ⟨xm, hxm, hr⟩
      choose x hx_norm hx_lt using hchoose
      refine ⟨x, hx_norm, ?_⟩
      let u : ℕ → EuclideanSpace ℂ (Fin d) := fun m ↦ opQuadVec A (x m)
      let v : ℕ → EuclideanSpace ℂ (Fin d) := fun m ↦ lam • opQuadVec B (x m)
      let z : ℕ → ℂ := fun m ↦ ∑ k : Fin d, star ⟪x m, B k (x m)⟫_ℂ * ⟪x m, A k (x m)⟫_ℂ
      have hu_le (m : ℕ) : ‖u m‖ ≤ opTupleJointNumericalRadius A := by
        rw [norm_opQuadVec]
        exact sqrt_sum_norm_inner_sq_le_opTupleJointNumericalRadius A (hx_norm m)
      have hv_le (m : ℕ) : ‖v m‖ ≤ opTupleJointNumericalRadius B := by
        rw [norm_smul, hlam, one_mul, norm_opQuadVec]
        exact sqrt_sum_norm_inner_sq_le_opTupleJointNumericalRadius B (hx_norm m)
      have huv_le (m : ℕ) :
          ‖u m + v m‖ ≤ opTupleJointNumericalRadius A + opTupleJointNumericalRadius B :=
        (norm_add_le _ _).trans (add_le_add (hu_le m) (hv_le m))
      have huv_gt (m : ℕ) : opTupleJointNumericalRadius A + opTupleJointNumericalRadius B -
          1 / ((m : ℝ) + 1) < ‖u m + v m‖ := by
        have hq : u m + v m = opQuadVec (A + lam • B) (x m) := by
          ext k; simp [u, v, opQuadVec, inner_add_right, inner_smul_right]
        rw [hq, norm_opQuadVec, ← hpar]
        exact hx_lt m
      have htend_inv : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have htend_uv : Filter.Tendsto (fun m : ℕ ↦ ‖u m + v m‖) Filter.atTop
          (nhds (opTupleJointNumericalRadius A + opTupleJointNumericalRadius B)) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
          (fun m ↦ (huv_gt m).le) huv_le
        simpa using tendsto_const_nhds.sub htend_inv
      have htend_u : Filter.Tendsto (fun m : ℕ ↦ ‖u m‖) Filter.atTop
          (nhds (opTupleJointNumericalRadius A)) := by
        have hlow (m : ℕ) : ‖u m + v m‖ - opTupleJointNumericalRadius B ≤ ‖u m‖ := by
          linarith [norm_add_le (u m) (v m), hv_le m]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlow hu_le
        simpa using htend_uv.sub (tendsto_const_nhds :
          Filter.Tendsto (fun _ : ℕ ↦ opTupleJointNumericalRadius B) Filter.atTop (nhds _))
      have htend_v : Filter.Tendsto (fun m : ℕ ↦ ‖v m‖) Filter.atTop
          (nhds (opTupleJointNumericalRadius B)) := by
        have hlow (m : ℕ) : ‖u m + v m‖ - opTupleJointNumericalRadius A ≤ ‖v m‖ := by
          linarith [norm_add_le (u m) (v m), hu_le m]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlow hv_le
        simpa using htend_uv.sub (tendsto_const_nhds :
          Filter.Tendsto (fun _ : ℕ ↦ opTupleJointNumericalRadius A) Filter.atTop (nhds _))
      have hz_eq (m : ℕ) : ‖⟪u m, v m⟫_ℂ‖ = ‖z m‖ := by
        rw [hinner_quad, norm_mul, hlam, one_mul, norm_star]
      have hz_le (m : ℕ) :
          ‖z m‖ ≤ opTupleJointNumericalRadius A * opTupleJointNumericalRadius B := by
        rw [← hz_eq m]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul (hu_le m) (hv_le m)
          (norm_nonneg _) (opTupleJointNumericalRadius_nonneg A))
      have hre_le_z (m : ℕ) : ⟪u m, v m⟫_ℝ ≤ ‖z m‖ := by
        rw [hre_inner, ← hz_eq m]
        exact Complex.re_le_norm _
      have hre_eq (m : ℕ) : ⟪u m, v m⟫_ℝ = (‖u m + v m‖ ^ 2 - ‖u m‖ ^ 2 - ‖v m‖ ^ 2) / 2 := by
        have hsq := norm_add_sq_real (u m) (v m)
        linarith
      have htend_re : Filter.Tendsto (fun m : ℕ ↦ ⟪u m, v m⟫_ℝ) Filter.atTop
          (nhds (opTupleJointNumericalRadius A * opTupleJointNumericalRadius B)) := by
        have hlim : Filter.Tendsto
            (fun m : ℕ ↦ (‖u m + v m‖ ^ 2 - ‖u m‖ ^ 2 - ‖v m‖ ^ 2) / 2) Filter.atTop
            (nhds (((opTupleJointNumericalRadius A + opTupleJointNumericalRadius B) ^ 2 -
              opTupleJointNumericalRadius A ^ 2 - opTupleJointNumericalRadius B ^ 2) / 2)) := by
          exact (((htend_uv.pow 2).sub (htend_u.pow 2)).sub (htend_v.pow 2)).div_const 2
        have hval : ((opTupleJointNumericalRadius A + opTupleJointNumericalRadius B) ^ 2 -
            opTupleJointNumericalRadius A ^ 2 - opTupleJointNumericalRadius B ^ 2) / 2 =
            opTupleJointNumericalRadius A * opTupleJointNumericalRadius B := by ring
        rw [hval] at hlim
        simpa only [← hre_eq] using hlim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le htend_re tendsto_const_nhds hre_le_z hz_le
  · rintro ⟨x, hx_norm, htend⟩
    by_cases hA0 : opTupleJointNumericalRadius A = 0
    · refine ⟨1, norm_one, le_antisymm ?_ ?_⟩
      · calc
          opTupleJointNumericalRadius (A + (1 : ℂ) • B) ≤
              opTupleJointNumericalRadius A + opTupleJointNumericalRadius ((1 : ℂ) • B) :=
            opTupleJointNumericalRadius_add_le _ _
          _ = opTupleJointNumericalRadius A + opTupleJointNumericalRadius B := by
            rw [opTupleJointNumericalRadius_smul, norm_one, one_mul]
      · have h1 := opTupleJointNumericalRadius_add_le (A + (1 : ℂ) • B) (-A)
        have hneg : opTupleJointNumericalRadius (-A) = 0 := by
          rw [← neg_one_smul ℂ A, opTupleJointNumericalRadius_smul, norm_neg, norm_one, one_mul,
            hA0]
        have hsum : A + (1 : ℂ) • B + (-A) = B := by ext k v; simp
        rw [hsum, hneg, add_zero] at h1
        linarith
    · by_cases hB0 : opTupleJointNumericalRadius B = 0
      · refine ⟨1, norm_one, le_antisymm ?_ ?_⟩
        · calc
            opTupleJointNumericalRadius (A + (1 : ℂ) • B) ≤
                opTupleJointNumericalRadius A + opTupleJointNumericalRadius ((1 : ℂ) • B) :=
              opTupleJointNumericalRadius_add_le _ _
            _ = opTupleJointNumericalRadius A + opTupleJointNumericalRadius B := by
              rw [opTupleJointNumericalRadius_smul, norm_one, one_mul]
        · have h1 := opTupleJointNumericalRadius_add_le (A + (1 : ℂ) • B) (-B)
          have hneg : opTupleJointNumericalRadius (-B) = 0 := by
            rw [← neg_one_smul ℂ B, opTupleJointNumericalRadius_smul, norm_neg, norm_one, one_mul,
              hB0]
          have hsum : A + (1 : ℂ) • B + (-B) = A := by ext k v; simp
          rw [hsum, hneg, add_zero] at h1
          linarith
      · have hωA_pos : 0 < opTupleJointNumericalRadius A :=
          lt_of_le_of_ne (opTupleJointNumericalRadius_nonneg A) (Ne.symm hA0)
        have hωB_pos : 0 < opTupleJointNumericalRadius B :=
          lt_of_le_of_ne (opTupleJointNumericalRadius_nonneg B) (Ne.symm hB0)
        have hprod_pos : 0 < opTupleJointNumericalRadius A * opTupleJointNumericalRadius B :=
          mul_pos hωA_pos hωB_pos
        let z : ℕ → ℂ := fun m ↦ ∑ k : Fin d, star ⟪x m, B k (x m)⟫_ℂ * ⟪x m, A k (x m)⟫_ℂ
        have hevent : ∀ᶠ m in Filter.atTop, 0 < ‖z m‖ :=
          htend.eventually (lt_mem_nhds hprod_pos)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hevent
        let w : ℕ → ℂ := fun m ↦ z (m + N) / (‖z (m + N)‖ : ℂ)
        have hw_mem (m : ℕ) : w m ∈ Metric.sphere (0 : ℂ) 1 := by
          have hpos : 0 < ‖z (m + N)‖ := hN (m + N) (Nat.le_add_left N m)
          simp only [w, mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hpos, div_self hpos.ne']
        obtain ⟨lam, hlam_mem, φ, hφ_mono, hφ_tend⟩ :=
          (isCompact_sphere (0 : ℂ) 1).tendsto_subseq hw_mem
        have hlam_norm : ‖lam‖ = 1 := mem_sphere_zero_iff_norm.mp hlam_mem
        refine ⟨lam, hlam_norm, le_antisymm ?_ ?_⟩
        · calc
            opTupleJointNumericalRadius (A + lam • B) ≤
                opTupleJointNumericalRadius A + opTupleJointNumericalRadius (lam • B) :=
              opTupleJointNumericalRadius_add_le _ _
            _ = opTupleJointNumericalRadius A + opTupleJointNumericalRadius B := by
              rw [opTupleJointNumericalRadius_smul, hlam_norm, one_mul]
        · let ψ : ℕ → ℕ := fun m ↦ φ m + N
          have hψ_tend_top : Filter.Tendsto ψ Filter.atTop Filter.atTop :=
            Filter.tendsto_atTop_mono (fun m ↦ Nat.le_add_right (φ m) N) hφ_mono.tendsto_atTop
          have hzψ_tend : Filter.Tendsto (fun m ↦ ‖z (ψ m)‖) Filter.atTop
              (nhds (opTupleJointNumericalRadius A * opTupleJointNumericalRadius B)) :=
            htend.comp hψ_tend_top
          let u : ℕ → EuclideanSpace ℂ (Fin d) := fun m ↦ opQuadVec A (x (ψ m))
          let v : ℕ → EuclideanSpace ℂ (Fin d) := fun m ↦ lam • opQuadVec B (x (ψ m))
          have hu_le (m : ℕ) : ‖u m‖ ≤ opTupleJointNumericalRadius A := by
            rw [norm_opQuadVec]
            exact sqrt_sum_norm_inner_sq_le_opTupleJointNumericalRadius A (hx_norm (ψ m))
          have hv_le (m : ℕ) : ‖v m‖ ≤ opTupleJointNumericalRadius B := by
            rw [norm_smul, hlam_norm, one_mul, norm_opQuadVec]
            exact sqrt_sum_norm_inner_sq_le_opTupleJointNumericalRadius B (hx_norm (ψ m))
          have hz_eq (m : ℕ) : ‖z (ψ m)‖ = ‖⟪u m, v m⟫_ℂ‖ := by
            rw [hinner_quad, norm_mul, hlam_norm, one_mul, norm_star]
          have hprod_le (m : ℕ) : ‖z (ψ m)‖ ≤ ‖u m‖ * ‖v m‖ := by
            rw [hz_eq m]; exact norm_inner_le_norm _ _
          have hu_low (m : ℕ) : ‖z (ψ m)‖ / opTupleJointNumericalRadius B ≤ ‖u m‖ := by
            rw [div_le_iff₀ hωB_pos]
            exact (hprod_le m).trans (mul_le_mul_of_nonneg_left (hv_le m) (norm_nonneg _))
          have hv_low (m : ℕ) : ‖z (ψ m)‖ / opTupleJointNumericalRadius A ≤ ‖v m‖ := by
            rw [div_le_iff₀ hωA_pos]
            calc
              ‖z (ψ m)‖ ≤ ‖u m‖ * ‖v m‖ := hprod_le m
              _ ≤ opTupleJointNumericalRadius A * ‖v m‖ :=
                mul_le_mul_of_nonneg_right (hu_le m) (norm_nonneg _)
              _ = ‖v m‖ * opTupleJointNumericalRadius A := mul_comm _ _
          have htend_u : Filter.Tendsto (fun m ↦ ‖u m‖) Filter.atTop
              (nhds (opTupleJointNumericalRadius A)) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hu_low hu_le
            have hdiv := hzψ_tend.div_const (opTupleJointNumericalRadius B)
            rwa [mul_div_cancel_right₀ _ hωB_pos.ne'] at hdiv
          have htend_v : Filter.Tendsto (fun m ↦ ‖v m‖) Filter.atTop
              (nhds (opTupleJointNumericalRadius B)) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hv_low hv_le
            have hdiv := hzψ_tend.div_const (opTupleJointNumericalRadius A)
            rwa [mul_div_cancel_left₀ _ hωA_pos.ne'] at hdiv
          have hre_uv_eq (m : ℕ) :
              ⟪u m, v m⟫_ℝ = ‖z (ψ m)‖ * (lam * star (w (φ m))).re := by
            rw [hre_inner, hinner_quad]
            have hpos : 0 < ‖z (ψ m)‖ := hN (ψ m) (Nat.le_add_left N (φ m))
            have hzn : (‖z (ψ m)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
            have hstar_eq : star (z (ψ m)) = (‖z (ψ m)‖ : ℂ) * star (w (φ m)) := by
              simp only [w, ψ, star_div₀, Complex.star_def, Complex.conj_ofReal]
              exact (mul_div_cancel₀ _ hzn).symm
            rw [hstar_eq]
            have hmul_eq : lam * ((‖z (ψ m)‖ : ℂ) * star (w (φ m))) =
                (‖z (ψ m)‖ : ℂ) * (lam * star (w (φ m))) := by ring
            rw [hmul_eq, Complex.re_ofReal_mul]
          have htend_factor : Filter.Tendsto (fun m ↦ (lam * star (w (φ m))).re) Filter.atTop
              (nhds 1) := by
            have hstar : Filter.Tendsto (fun m ↦ star (w (φ m))) Filter.atTop (nhds (star lam)) :=
              continuous_star.continuousAt.tendsto.comp hφ_tend
            have hmul : Filter.Tendsto (fun m ↦ lam * star (w (φ m))) Filter.atTop
                (nhds (lam * star lam)) := tendsto_const_nhds.mul hstar
            have h1 : lam * star lam = (1 : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam_norm]
              simp
            rw [h1] at hmul
            have hre := Complex.continuous_re.continuousAt.tendsto.comp hmul
            rw [Complex.one_re] at hre
            exact hre
          have htend_re : Filter.Tendsto (fun m ↦ ⟪u m, v m⟫_ℝ) Filter.atTop
              (nhds (opTupleJointNumericalRadius A * opTupleJointNumericalRadius B)) := by
            have hmul := hzψ_tend.mul htend_factor
            rw [mul_one] at hmul
            simpa only [← hre_uv_eq] using hmul
          have htend_sq : Filter.Tendsto (fun m ↦ ‖u m + v m‖ ^ 2) Filter.atTop
              (nhds ((opTupleJointNumericalRadius A + opTupleJointNumericalRadius B) ^ 2)) := by
            have hlim := ((htend_u.pow 2).add (htend_v.pow 2)).add
              (tendsto_const_nhds.mul htend_re :
                Filter.Tendsto (fun m ↦ (2 : ℝ) * ⟪u m, v m⟫_ℝ) Filter.atTop
                  (nhds (2 * (opTupleJointNumericalRadius A * opTupleJointNumericalRadius B))))
            have hval : opTupleJointNumericalRadius A ^ 2 + opTupleJointNumericalRadius B ^ 2 +
                2 * (opTupleJointNumericalRadius A * opTupleJointNumericalRadius B) =
                (opTupleJointNumericalRadius A + opTupleJointNumericalRadius B) ^ 2 := by ring
            rw [hval] at hlim
            exact Filter.Tendsto.congr (fun m ↦ by rw [norm_add_sq_real]; ring) hlim
          have htend_uv : Filter.Tendsto (fun m ↦ ‖u m + v m‖) Filter.atTop
              (nhds (opTupleJointNumericalRadius A + opTupleJointNumericalRadius B)) := by
            have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq).congr
              (fun m ↦ Real.sqrt_sq (norm_nonneg _))
            have hnonneg : 0 ≤ opTupleJointNumericalRadius A + opTupleJointNumericalRadius B :=
              add_nonneg (opTupleJointNumericalRadius_nonneg A)
                (opTupleJointNumericalRadius_nonneg B)
            rwa [Real.sqrt_sq hnonneg] at hsqrt
          have hle_const (m : ℕ) : ‖u m + v m‖ ≤ opTupleJointNumericalRadius (A + lam • B) := by
            have hq : u m + v m = opQuadVec (A + lam • B) (x (ψ m)) := by
              ext k; simp [u, v, opQuadVec, inner_add_right, inner_smul_right]
            rw [hq, norm_opQuadVec]
            exact sqrt_sum_norm_inner_sq_le_opTupleJointNumericalRadius (A + lam • B)
              (hx_norm (ψ m))
          exact le_of_tendsto htend_uv (Filter.Eventually.of_forall hle_const)

private def ell2DiagMap :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun x := ⟨fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * x n, by
    refine x.2.mono' (fun n ↦ ?_)
    have hc_nonneg : 0 ≤ 1 - 1 / ((n : ℝ) + 1) := by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have hc_le : 1 - 1 / ((n : ℝ) + 1) ≤ 1 := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) hc_le⟩
  map_add' x y := by ext n; simp only [lp.coeFn_add, Pi.add_apply]; ring
  map_smul' c x := by ext n; simp; ring

private def ell2DiagOp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  ell2DiagMap.mkContinuous 1 fun x ↦ by
    rw [one_mul]
    have hp0 : (0 : ℝ) < (2 : ENNReal).toReal := by simp
    have h2r : (2 : ENNReal).toReal = 2 := by simp
    have hsq : ‖ell2DiagMap x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hr := lp.norm_rpow_eq_tsum hp0 (ell2DiagMap x)
      have hx := lp.norm_rpow_eq_tsum hp0 x
      rw [h2r] at hr hx
      simp only [Real.rpow_two] at hr hx
      rw [hr, hx]
      have hsum_x : Summable fun n : ℕ ↦ ‖x n‖ ^ 2 := by
        simpa [h2r] using x.2.summable hp0
      have hsum_y : Summable fun n : ℕ ↦ ‖ell2DiagMap x n‖ ^ 2 := by
        simpa [h2r] using (ell2DiagMap x).2.summable hp0
      refine hsum_y.tsum_le_tsum (fun n ↦ ?_) hsum_x
      refine sq_le_sq' ?_ ?_
      · linarith [norm_nonneg (ell2DiagMap x n), norm_nonneg (x n)]
      · have hc_nonneg : 0 ≤ 1 - 1 / ((n : ℝ) + 1) := by
          have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith
        have hc_le : 1 - 1 / ((n : ℝ) + 1) ≤ 1 := by
          linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        change ‖((1 - 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * x n‖ ≤ ‖x n‖
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) hc_le
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Counterexample to the infinite-dimensional trailing claim of Remark 2**
(`Subdifferential_of_the_joint_numerical_radius.tex`, Section 3, line 277):
on the infinite-dimensional Hilbert space `ℋ = ℓ²(ℕ)` (`lp (fun _ : ℕ ↦ ℂ) 2`), there exist
`A, B : Fin 1 → (ℋ →L[ℂ] ℋ)` that are norm parallel (`IsOpTupleJointNumericalRadiusParallel A B`),
yet there exists **no** unit vector `x : ℋ` satisfying
`‖∑ k, star ⟪x, B k x⟫_ℂ * ⟪x, A k x⟫_ℂ‖ = ω(A) * ω(B)`. -/
theorem exists_opTupleParallel_no_single_unit_vector :
    ∃ (A B : Fin 1 → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)),
      IsOpTupleJointNumericalRadiusParallel A B ∧
      ¬ ∃ x : lp (fun _ : ℕ ↦ ℂ) 2, ‖x‖ = 1 ∧
        ‖∑ k : Fin 1, star ⟪x, B k x⟫_ℂ * ⟪x, A k x⟫_ℂ‖ =
          opTupleJointNumericalRadius A * opTupleJointNumericalRadius B := by
  let A : Fin 1 → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := fun _ ↦ ell2DiagOp
  have hωA : opTupleJointNumericalRadius A = 1 := by
    refine le_antisymm ?_ ?_
    · rw [opTupleJointNumericalRadius_le_iff zero_le_one]
      intro x hx
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Real.sqrt_sq (norm_nonneg _)]
      have h1 : ‖⟪x, ell2DiagOp x⟫_ℂ‖ ≤ ‖x‖ * ‖ell2DiagOp x‖ := norm_inner_le_norm _ _
      have h2 : ‖ell2DiagOp‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
      have h3 : ‖ell2DiagOp x‖ ≤ 1 * ‖x‖ :=
        (ell2DiagOp.le_opNorm x).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))
      calc
        ‖⟪x, A 0 x⟫_ℂ‖ = ‖⟪x, ell2DiagOp x⟫_ℂ‖ := rfl
        _ ≤ ‖x‖ * (1 * ‖x‖) := h1.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
        _ = 1 := by rw [hx]; ring
    · refine le_of_tendsto (x := Filter.atTop) (f := fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 1)) ?_ ?_
      · simpa using (tendsto_const_nhds :
          Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1)).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 0))
      · refine Filter.Eventually.of_forall fun m ↦ ?_
        let em : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 m (1 : ℂ)
        have hem : ‖em‖ = 1 := by
          simp [em, lp.norm_single]
        have hle := sqrt_sum_norm_inner_sq_le_opTupleJointNumericalRadius A hem
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          Real.sqrt_sq (norm_nonneg _)] at hle
        have hinner : ⟪em, ell2DiagOp em⟫_ℂ = ((1 - 1 / ((m : ℝ) + 1) : ℝ) : ℂ) := by
          rw [lp.inner_single_left, RCLike.inner_apply', starRingEnd_apply]
          simp [em, lp.single_apply, ell2DiagOp, ell2DiagMap]
        have hc_nonneg : 0 ≤ 1 - 1 / ((m : ℝ) + 1) := by
          have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith
        have hnorm_inner : ‖⟪em, ell2DiagOp em⟫_ℂ‖ = 1 - 1 / ((m : ℝ) + 1) := by
          rw [hinner, Complex.norm_real, Real.norm_of_nonneg hc_nonneg]
        exact hnorm_inner ▸ hle
  refine ⟨A, A, ⟨1, norm_one, ?_⟩, ?_⟩
  · have h2A : A + (1 : ℂ) • A = (2 : ℂ) • A := by
      ext k x n; simp [two_mul]
    rw [h2A, opTupleJointNumericalRadius_smul, Complex.norm_ofNat, hωA]
    norm_num
  · rintro ⟨x, hx_norm, hcs⟩
    have hinner_re : (⟪x, ell2DiagOp x⟫_ℂ).re =
        ∑' n : ℕ, (1 - 1 / ((n : ℝ) + 1)) * ‖x n‖ ^ 2 := by
      rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner x (ell2DiagOp x))]
      refine tsum_congr fun n ↦ ?_
      rw [RCLike.inner_apply', starRingEnd_apply]
      change (star (x n) * (((1 - 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * x n)).re = _
      have hxc : star (x n) * x n = ((‖x n‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      have hmul : star (x n) * (((1 - 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * x n) =
          (((1 - 1 / ((n : ℝ) + 1)) * ‖x n‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_left_comm, hxc, ← Complex.ofReal_mul]
      rw [hmul, Complex.ofReal_re]
    have hinner_im : (⟪x, ell2DiagOp x⟫_ℂ).im = 0 := by
      rw [lp.inner_eq_tsum, Complex.im_tsum (lp.summable_inner x (ell2DiagOp x))]
      refine (tsum_congr fun n ↦ ?_).trans tsum_zero
      rw [RCLike.inner_apply', starRingEnd_apply]
      change (star (x n) * (((1 - 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * x n)).im = 0
      have hxc : star (x n) * x n = ((‖x n‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      have hmul : star (x n) * (((1 - 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * x n) =
          (((1 - 1 / ((n : ℝ) + 1)) * ‖x n‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_left_comm, hxc, ← Complex.ofReal_mul]
      rw [hmul, Complex.ofReal_im]
    have hx_sum : (∑' n : ℕ, ‖x n‖ ^ 2) = 1 := by
      have hp0 : (0 : ℝ) < (2 : ENNReal).toReal := by simp
      have h2r : (2 : ENNReal).toReal = 2 := by simp
      have hx := lp.norm_rpow_eq_tsum hp0 x
      rw [h2r, hx_norm, Real.one_rpow] at hx
      simpa using hx.symm
    have hex_n0 : ∃ n₀ : ℕ, x n₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : (∑' n : ℕ, ‖x n‖ ^ 2) = 0 := by simp [hall]
      linarith
    obtain ⟨n₀, hn₀⟩ := hex_n0
    have hp0 : (0 : ℝ) < (2 : ENNReal).toReal := by simp
    have h2r : (2 : ENNReal).toReal = 2 := by simp
    have hsum_sq : Summable fun n : ℕ ↦ ‖x n‖ ^ 2 := by
      simpa [h2r] using x.2.summable hp0
    have hsum_inv : Summable fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * ‖x n‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum_sq
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact mul_le_of_le_one_left (sq_nonneg _) hle
    have hsum_sub : Summable fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 1)) * ‖x n‖ ^ 2 := by
      simpa [sub_mul] using hsum_sq.sub hsum_inv
    have hre_lt : (⟪x, ell2DiagOp x⟫_ℂ).re < 1 := by
      have hdiff : 1 - (⟪x, ell2DiagOp x⟫_ℂ).re = ∑' n : ℕ, (1 / ((n : ℝ) + 1)) * ‖x n‖ ^ 2 := by
        rw [hinner_re]
        have hsub : (∑' n : ℕ, ‖x n‖ ^ 2) - ∑' n : ℕ, (1 - 1 / ((n : ℝ) + 1)) * ‖x n‖ ^ 2 =
            ∑' n : ℕ, (‖x n‖ ^ 2 - (1 - 1 / ((n : ℝ) + 1)) * ‖x n‖ ^ 2) :=
          (hsum_sq.tsum_sub hsum_sub).symm
        rw [hx_sum] at hsub
        rw [hsub]
        refine tsum_congr fun n ↦ by ring
      have hpos_term : 0 < (1 / ((n₀ : ℝ) + 1)) * ‖x n₀‖ ^ 2 :=
        mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hn₀))
      have hge_term : (1 / ((n₀ : ℝ) + 1)) * ‖x n₀‖ ^ 2 ≤
          ∑' n : ℕ, (1 / ((n : ℝ) + 1)) * ‖x n‖ ^ 2 :=
        hsum_inv.le_tsum n₀ (fun n _ ↦ by positivity)
      linarith
    have hre_nonneg : 0 ≤ (⟪x, ell2DiagOp x⟫_ℂ).re := by
      rw [hinner_re]
      refine tsum_nonneg fun n ↦ mul_nonneg ?_ (sq_nonneg _)
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have hnorm_lt : ‖⟪x, ell2DiagOp x⟫_ℂ‖ < 1 := by
      have hnorm_eq : ‖⟪x, ell2DiagOp x⟫_ℂ‖ = (⟪x, ell2DiagOp x⟫_ℂ).re := by
        have heq : ⟪x, ell2DiagOp x⟫_ℂ = ((⟪x, ell2DiagOp x⟫_ℂ).re : ℂ) := by
          apply Complex.ext <;> simp [hinner_im]
        rw [heq, Complex.norm_real, Real.norm_of_nonneg hre_nonneg, Complex.ofReal_re]
      exact hnorm_eq ▸ hre_lt
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton] at hcs
    rw [hωA, mul_one] at hcs
    have hsq_eq : ‖star ⟪x, ell2DiagOp x⟫_ℂ * ⟪x, ell2DiagOp x⟫_ℂ‖ = ‖⟪x, ell2DiagOp x⟫_ℂ‖ ^ 2 := by
      rw [norm_mul, norm_star, sq]
    change ‖star ⟪x, ell2DiagOp x⟫_ℂ * ⟪x, ell2DiagOp x⟫_ℂ‖ = 1 at hcs
    rw [hsq_eq] at hcs
    have hlt_sq : ‖⟪x, ell2DiagOp x⟫_ℂ‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg ⟪x, ell2DiagOp x⟫_ℂ]
    linarith

/-- Coordinate-projection tuple `Fin d → (ℋ →L[ℂ] ℋ)` associated to an operator
`T : ℋ →L[ℂ] PiLp 2 (fun _ : Fin d ↦ ℋ)` in `ℬ(ℋ, ℋ^d)`. -/
@[expose] def bhHdCoordTuple {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] {d : ℕ}
    (T : ℋ →L[ℂ] PiLp 2 (fun _ : Fin d ↦ ℋ)) : Fin d → (ℋ →L[ℂ] ℋ) :=
  fun k ↦ (PiLp.proj 2 (fun _ : Fin d ↦ ℋ) k) ∘L T

/-- Unfolding lemma for `bhHdCoordTuple`. -/
theorem bhHdCoordTuple_apply {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] {d : ℕ}
    (T : ℋ →L[ℂ] PiLp 2 (fun _ : Fin d ↦ ℋ)) (k : Fin d) (x : ℋ) :
    bhHdCoordTuple T k x = (T x).ofLp k := by
  simp [bhHdCoordTuple]

/-- Joint numerical radius on `ℬ(ℋ, ℋ^d) = (ℋ →L[ℂ] PiLp 2 (fun _ : Fin d ↦ ℋ))`. -/
@[expose] def jointNumericalRadiusBHHd {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {d : ℕ} (T : ℋ →L[ℂ] PiLp 2 (fun _ : Fin d ↦ ℋ)) : ℝ :=
  opTupleJointNumericalRadius (bhHdCoordTuple T)

/-- Unfolding lemma for `jointNumericalRadiusBHHd`. -/
theorem jointNumericalRadiusBHHd_def {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {d : ℕ} (T : ℋ →L[ℂ] PiLp 2 (fun _ : Fin d ↦ ℋ)) :
    jointNumericalRadiusBHHd T = opTupleJointNumericalRadius (bhHdCoordTuple T) :=
  rfl

/-- Norm parallelism in `(ℋ →L[ℂ] PiLp 2 (fun _ : Fin d ↦ ℋ), jointNumericalRadiusBHHd)`. -/
@[expose] def IsJointNumericalRadiusParallelBHHd {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {d : ℕ} (T₁ T₂ : ℋ →L[ℂ] PiLp 2 (fun _ : Fin d ↦ ℋ)) : Prop :=
  ∃ lam : ℂ, ‖lam‖ = 1 ∧
    jointNumericalRadiusBHHd (T₁ + lam • T₂) =
      jointNumericalRadiusBHHd T₁ + jointNumericalRadiusBHHd T₂

/-- Unfolding lemma for `IsJointNumericalRadiusParallelBHHd`. -/
theorem isJointNumericalRadiusParallelBHHd_def {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {d : ℕ} (T₁ T₂ : ℋ →L[ℂ] PiLp 2 (fun _ : Fin d ↦ ℋ)) :
    IsJointNumericalRadiusParallelBHHd T₁ T₂ ↔
      ∃ lam : ℂ, ‖lam‖ = 1 ∧
        jointNumericalRadiusBHHd (T₁ + lam • T₂) =
          jointNumericalRadiusBHHd T₁ + jointNumericalRadiusBHHd T₂ :=
  Iff.rfl

private lemma bhHdCoordTuple_add_smul {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {d : ℕ} (T₁ T₂ : ℋ →L[ℂ] PiLp 2 (fun _ : Fin d ↦ ℋ))
    (lam : ℂ) :
    bhHdCoordTuple (T₁ + lam • T₂) = bhHdCoordTuple T₁ + lam • bhHdCoordTuple T₂ := by
  ext k x
  simp [bhHdCoordTuple]

/-- Sharp sequence characterization of norm parallelism in `ℬ(ℋ, ℋ^d)` (`Section 3, Remark 2`
infinite-dimensional repair). -/
theorem isJointNumericalRadiusParallelBHHd_iff_tendsto_seq
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [Nontrivial ℋ]
    {d : ℕ} (T₁ T₂ : ℋ →L[ℂ] PiLp 2 (fun _ : Fin d ↦ ℋ)) :
    IsJointNumericalRadiusParallelBHHd T₁ T₂ ↔
      ∃ x : ℕ → ℋ, (∀ m : ℕ, ‖x m‖ = 1) ∧
        Filter.Tendsto
          (fun m : ℕ ↦
            ‖∑ k : Fin d, star ⟪x m, (T₂ (x m)).ofLp k⟫_ℂ * ⟪x m, (T₁ (x m)).ofLp k⟫_ℂ‖)
          Filter.atTop
          (nhds (jointNumericalRadiusBHHd T₁ * jointNumericalRadiusBHHd T₂)) := by
  have hequiv : IsJointNumericalRadiusParallelBHHd T₁ T₂ ↔
      IsOpTupleJointNumericalRadiusParallel (bhHdCoordTuple T₁) (bhHdCoordTuple T₂) := by
    simp only [IsJointNumericalRadiusParallelBHHd, IsOpTupleJointNumericalRadiusParallel,
      jointNumericalRadiusBHHd, bhHdCoordTuple_add_smul]
  rw [hequiv]
  simpa only [jointNumericalRadiusBHHd, bhHdCoordTuple_apply] using
    isOpTupleJointNumericalRadiusParallel_iff_tendsto_seq
      (bhHdCoordTuple T₁) (bhHdCoordTuple T₂)

/-- Infinite-dimensional counterexample in `ℬ(ℋ, ℋ^1)` refuting the literal single-unit-vector
claim in the trailing sentence of Section 3 Remark 2 (`line 277`). -/
theorem exists_bhHdParallel_no_single_unit_vector :
    ∃ (T₁ T₂ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] PiLp 2 (fun _ : Fin 1 ↦ lp (fun _ : ℕ ↦ ℂ) 2)),
      IsJointNumericalRadiusParallelBHHd T₁ T₂ ∧
      ¬ ∃ x : lp (fun _ : ℕ ↦ ℂ) 2, ‖x‖ = 1 ∧
        ‖∑ k : Fin 1, star ⟪x, (T₂ x).ofLp k⟫_ℂ * ⟪x, (T₁ x).ofLp k⟫_ℂ‖ =
          jointNumericalRadiusBHHd T₁ * jointNumericalRadiusBHHd T₂ := by
  obtain ⟨A, B, hpar, hno⟩ := exists_opTupleParallel_no_single_unit_vector
  let mkBHHd : (Fin 1 → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) →
      (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] PiLp 2 (fun _ : Fin 1 ↦ lp (fun _ : ℕ ↦ ℂ) 2)) :=
    fun F ↦ (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi (fun k ↦ F k)
  have hB_eq (F : Fin 1 → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))
      (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : Fin 1) : ((mkBHHd F) x).ofLp k = F k x :=
    rfl
  have hcoord (F : Fin 1 → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) :
      bhHdCoordTuple (mkBHHd F) = F := by
    ext k x n
    rfl
  refine ⟨mkBHHd A, mkBHHd B, ?_, ?_⟩
  · rcases hpar with ⟨lam, hlam, hω⟩
    refine ⟨lam, hlam, ?_⟩
    simpa only [jointNumericalRadiusBHHd, bhHdCoordTuple_add_smul, hcoord] using hω
  · simpa only [jointNumericalRadiusBHHd, hcoord, hB_eq] using hno

end HilbertSpaceRemark2

end Papers.arxiv_2201_03055

end

