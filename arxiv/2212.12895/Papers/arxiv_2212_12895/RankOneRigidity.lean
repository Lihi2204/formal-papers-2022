module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wenhua Qian, Dandan Xiao, Tanghong Tao, Wenming Wu, and Xin Yi, "Joint spectrum shrinking maps
on projections", arXiv:2212.12895 (arXiv:2212.12895v1), https://arxiv.org/abs/2212.12895.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2212_12895.UnitaryRigidity
public import Papers.arxiv_2212_12895.RankOnePreserving

/-!
# Unitary and Antiunitary Rigidity for General and Rank-One Projections

Full five-way `TFAE` characterizations for surjective maps on `StarProj H` shrinking or preserving
`k`-tuple joint spectra (`k ≥ 3`, Theorem 1.2 / `\label{thm 3.3}`) and for surjective maps on
`GrassmannProj H 1` shrinking or preserving `k`-tuple joint spectra (`k ≥ n + 1`, Theorem 1.4 /
`\label{thm 4.14}`), together with orthogonality preservation, orthogonal-sum
order preservation, and the sharpness counterexample on
`EuclideanSpace ℂ (Fin 3)` (final Remark of Section 4.2) showing that preserving `n`-tuple
rank-one joint spectra does not force orthogonality preservation or unitary/antiunitary
implementability.

## Main declarations

* `Papers.arxiv_2212_12895.tfae_three_of_surjective_finrank_ge_three`,
  `Papers.arxiv_2212_12895.tfae_three_starProj_of_surjective_finrank_ge_three`: full 5-way
  `TFAE` characterization of surjective maps `φ : StarProj H → StarProj H` shrinking or preserving
  `k`-tuple joint spectra (`k ≥ 3`) as unitary or antiunitary conjugations.
* `Papers.arxiv_2212_12895.preserves_orthogonality_of_isJointSpectrumShrinkingRankOne_succ`:
  surjective maps on `GrassmannProj H 1` shrinking `(n + 1)`-tuple joint spectra preserve
  orthogonality.
* `Papers.arxiv_2212_12895.le_sum_map_of_isJointSpectrumShrinkingRankOne_succ`,
  `Papers.arxiv_2212_12895.sum_map_eq_of_isJointSpectrumShrinkingRankOne_succ`: order and sum
  preservation on mutually orthogonal rank-one families.
* `Papers.arxiv_2212_12895.tfae_rankOne_more_of_surjective_finrank_ge_three`,
  `Papers.arxiv_2212_12895.tfae_rankOne_more_starProj_of_surjective_finrank_ge_three`: full
  5-way `TFAE` characterization of surjective maps `ϕ : GrassmannProj H 1 → GrassmannProj H 1`
  shrinking or preserving `k`-tuple joint spectra (`k ≥ n + 1`) as unitary or antiunitary
  conjugations.
* `Papers.arxiv_2212_12895.remark_rankOne_nTuple_not_orthogonal`: explicit sharpness witness on
  `EuclideanSpace ℂ (Fin 3)` (final Remark of Section 4.2).

## Source correspondence

* `tfae_three_of_surjective_finrank_ge_three`,
  `tfae_three_starProj_of_surjective_finrank_ge_three`: `\label{thm 3.3}` of
  `main.tex` (`arXiv:2212.12895v1`, lines 148–158 and 583–593).
* `preserves_orthogonality_of_isJointSpectrumShrinkingRankOne_succ`: `\label{lem 4.10}`.
* `le_sum_map_of_isJointSpectrumShrinkingRankOne_succ`,
  `sum_map_eq_of_isJointSpectrumShrinkingRankOne_succ`: `\label{lem 4.11}`.
* `tfae_rankOne_more_of_surjective_finrank_ge_three`,
  `tfae_rankOne_more_starProj_of_surjective_finrank_ge_three`: `\label{thm 4.14}` (lines 188–198
  and 800–810).
* `remark_rankOne_nTuple_not_orthogonal`: Remark following `\label{thm 4.14}` (lines 813–818).
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace Papers.arxiv_2212_12895

/-! ### Part 1: Theorem 1.2 for general projections -/

section GeneralThreeRigidity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

/-- Main rigidity characterization of surjective maps `φ : StarProj H → StarProj H` shrinking or
preserving the joint spectrum of `k ≥ 3` projections (`3 ≤ Module.finrank ℂ H`):
all five conditions are equivalent, and any such map is implemented by unitary conjugation
`P ↦ U^* P U` or antiunitary conjugation `P ↦ U^* P U`. -/
theorem tfae_three_of_surjective_finrank_ge_three (hn : 3 ≤ Module.finrank ℂ H)
    {φ : StarProj H → StarProj H} (hsurj : Function.Surjective φ) :
    [ ∃ k₀ ≥ 3, IsJointSpectrumShrinking k₀ φ,
      ∃ k₀ ≥ 3, IsJointSpectrumPreserving k₀ φ,
      ∀ k ≥ 3, IsJointSpectrumShrinking k φ,
      ∀ k ≥ 3, IsJointSpectrumPreserving k φ,
      (∃ U : H ≃ₗᵢ[ℂ] H, ∀ P : StarProj H, (φ P).1 = ContinuousLinearMap.unitaryStarConj U P.1) ∨
        (∃ U : H ≃ₗᵢ⋆[ℂ] H,
          ∀ P : StarProj H, (φ P).1 = ContinuousLinearMap.antiunitaryConj U P.1) ].TFAE := by
  tfae_have 5 → 4 := fun hU k _ ↦ isJointSpectrumPreserving_of_unitary_or_antiunitary hU k
  tfae_have 4 → 3 := fun h4 k hk ↦ (h4 k hk).isJointSpectrumShrinking
  tfae_have 3 → 1 := fun h3 ↦ ⟨3, le_rfl, h3 3 le_rfl⟩
  tfae_have 4 → 2 := fun h4 ↦ ⟨3, le_rfl, h4 3 le_rfl⟩
  tfae_have 2 → 1 := by rintro ⟨k₀, hk₀, h2⟩; exact ⟨k₀, hk₀, h2.isJointSpectrumShrinking⟩
  tfae_have 1 → 5 := by
    rintro ⟨k₀, hk₀, h1⟩
    have hφ3 : IsJointSpectrumShrinking 3 φ := h1.mono hk₀
    have hφ2 : IsJointSpectrumShrinking 2 φ := h1.mono (by omega)
    obtain ⟨α, β, f, hφ_eq⟩ := exists_semilinear_basis_data_of_isJointSpectrumShrinking hn hsurj hφ2
    exact unitary_or_antiunitary_of_inducedProjMap_three (by omega) (funext hφ_eq) hφ3
  tfae_finish

/-- Bundled `StarProj H`-valued version of `\label{thm 3.3}`
(`tfae_three_of_surjective_finrank_ge_three`). -/
theorem tfae_three_starProj_of_surjective_finrank_ge_three (hn : 3 ≤ Module.finrank ℂ H)
    {φ : StarProj H → StarProj H} (hsurj : Function.Surjective φ) :
    [ ∃ k₀ ≥ 3, IsJointSpectrumShrinking k₀ φ,
      ∃ k₀ ≥ 3, IsJointSpectrumPreserving k₀ φ,
      ∀ k ≥ 3, IsJointSpectrumShrinking k φ,
      ∀ k ≥ 3, IsJointSpectrumPreserving k φ,
      (∃ U : H ≃ₗᵢ[ℂ] H, φ = unitaryConjStarProj U) ∨
        (∃ U : H ≃ₗᵢ⋆[ℂ] H, φ = antiunitaryConjStarProj U) ].TFAE := by
  tfae_have 5 → 4 := by
    rintro (⟨U, rfl⟩ | ⟨U, rfl⟩) k _
    · exact isJointSpectrumPreserving_of_unitary_or_antiunitary (Or.inl ⟨U, fun _ ↦ rfl⟩) k
    · exact isJointSpectrumPreserving_of_unitary_or_antiunitary (Or.inr ⟨U, fun _ ↦ rfl⟩) k
  tfae_have 4 → 3 := fun h4 k hk ↦ (h4 k hk).isJointSpectrumShrinking
  tfae_have 3 → 1 := fun h3 ↦ ⟨3, le_rfl, h3 3 le_rfl⟩
  tfae_have 4 → 2 := fun h4 ↦ ⟨3, le_rfl, h4 3 le_rfl⟩
  tfae_have 2 → 1 := by rintro ⟨k₀, hk₀, h2⟩; exact ⟨k₀, hk₀, h2.isJointSpectrumShrinking⟩
  tfae_have 1 → 5 := by
    rintro ⟨k₀, hk₀, h1⟩
    have hφ3 : IsJointSpectrumShrinking 3 φ := h1.mono hk₀
    have hφ2 : IsJointSpectrumShrinking 2 φ := h1.mono (by omega)
    obtain ⟨α, β, f, hφ_eq⟩ := exists_semilinear_basis_data_of_isJointSpectrumShrinking hn hsurj hφ2
    rcases unitary_or_antiunitary_of_inducedProjMap_three (by omega) (funext hφ_eq) hφ3 with
      ⟨U, hU⟩ | ⟨U, hU⟩
    · exact Or.inl ⟨U, funext fun P ↦ starProj_ext (hU P)⟩
    · exact Or.inr ⟨U, funext fun P ↦ starProj_ext (hU P)⟩
  tfae_finish

end GeneralThreeRigidity

/-! ### Part 2: Orthogonality and orthogonal sums for `(n + 1)`-tuple rank-one shrinking -/

section RankOneSuccRigidity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isUnit_one_sub_smul_starProj [FiniteDimensional ℂ H] (R : StarProj H) {t : ℂ}
    (ht : t ≠ 1) : IsUnit (1 - t • R.1) := by
  rw [ContinuousLinearMap.isUnit_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hsub : x - t • R.1 x = 0 := by simpa [LinearMap.mem_ker] using hx
  have hx_eq : x = t • R.1 x := sub_eq_zero.mp hsub
  have hRx : R.1 x = x := by
    calc
      R.1 x = R.1 (t • R.1 x) := congrArg R.1 hx_eq
      _ = t • (R.1 * R.1) x := by rw [map_smul]; rfl
      _ = t • R.1 x := by rw [R.2.isIdempotentElem.eq]
      _ = x := hx_eq.symm
  have h1t : (1 - t) • x = 0 := by
    rw [sub_smul, one_smul, ← hRx]
    exact hRx.symm ▸ hsub
  exact (smul_eq_zero.mp h1t).resolve_left (sub_ne_zero.mpr ht.symm)

private lemma projRank_projISupS_rankOne_of_orth [FiniteDimensional ℂ H] :
    ∀ {m : ℕ} (E : Fin m → GrassmannProj H 1),
      (∀ i j : Fin m, i ≠ j → (E i).1.1 * (E j).1.1 = 0) →
      (projISupS (fun i ↦ (E i).1)).1.projRank = m
  | 0, E, _ => by
    have h0 : projISupS (fun i : Fin 0 ↦ (E i).1) = 0 := starProj_ext_projRange.mpr (by simp)
    rw [h0, val_zero_starProj, ContinuousLinearMap.projRank_zero]
  | m + 1, E, horth => by
    let E₀ : Fin m → GrassmannProj H 1 := fun i ↦ E i.castSucc
    have horth₀ : ∀ i j : Fin m, i ≠ j → (E₀ i).1.1 * (E₀ j).1.1 = 0 :=
      fun i j hij ↦ horth i.castSucc j.castSucc ((Fin.castSucc_injective m).ne hij)
    have ih : (projISupS (fun i ↦ (E₀ i).1)).1.projRank = m :=
      projRank_projISupS_rankOne_of_orth E₀ horth₀
    let S₀ : StarProj H := projISupS (fun i ↦ (E₀ i).1)
    have hsplit : projISupS (fun i ↦ (E i).1) = projJoinS S₀ (E (Fin.last m)).1 := by
      rw [starProj_ext_projRange, val_projISupS, ContinuousLinearMap.projRange_projISup,
        val_projJoinS, ContinuousLinearMap.projRange_projJoin, val_projISupS,
        ContinuousLinearMap.projRange_projISup]
      refine le_antisymm (iSup_le fun j ↦ Fin.lastCases le_sup_right
        (fun i ↦ le_trans (le_iSup (fun k : Fin m ↦ (E₀ k).1.1.projRange) i) le_sup_left) j) ?_
      exact sup_le (iSup_le fun i ↦ le_iSup (fun j ↦ (E j).1.1.projRange) i.castSucc)
        (le_iSup (fun j ↦ (E j).1.1.projRange) (Fin.last m))
    have hmul0 : S₀.1 * (E (Fin.last m)).1.1 = 0 := by
      rw [val_projISupS,
        IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero (fun i ↦ (E₀ i).1.2) horth₀,
        Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ ↦ horth i.castSucc (Fin.last m) ?_
      exact Fin.ne_of_lt (Fin.castSucc_lt_last i)
    have hmeet0 : projMeetS S₀ (E (Fin.last m)).1 = 0 := by
      rw [starProj_ext_projRange, val_projMeetS, ContinuousLinearMap.projRange_projMeet,
        val_zero_starProj, ContinuousLinearMap.projRange_zero, Submodule.eq_bot_iff]
      rintro x ⟨hx1, hx2⟩
      have h1 : S₀.1 x = x := (S₀.2.mem_projRange_iff x).mp hx1
      have h2 : (E (Fin.last m)).1.1 x = x := ((E (Fin.last m)).1.2.mem_projRange_iff x).mp hx2
      have h0 : (S₀.1 * (E (Fin.last m)).1.1) x = 0 := DFunLike.congr_fun hmul0 x
      change S₀.1 ((E (Fin.last m)).1.1 x) = 0 at h0
      rwa [h2, h1] at h0
    have hmod := projRank_projJoinS_add_projRank_projMeetS S₀ (E (Fin.last m)).1
    rw [← hsplit, hmeet0, val_zero_starProj, ContinuousLinearMap.projRank_zero, add_zero,
      ih, (E (Fin.last m)).2] at hmod
    exact hmod

private lemma exists_orth_rankOne_extension [FiniteDimensional ℂ H] {k : ℕ}
    (Q : Fin k → GrassmannProj H 1)
    (horth : ∀ i j : Fin k, i ≠ j → (Q i).1.1 * (Q j).1.1 = 0) :
    ∃ R : Fin (Module.finrank ℂ H - k) → GrassmannProj H 1,
      (∀ i j, i ≠ j → (R i).1.1 * (R j).1.1 = 0) ∧
      (∀ (i : Fin k) (j : Fin (Module.finrank ℂ H - k)), (Q i).1.1 * (R j).1.1 = 0) ∧
      (∑ i : Fin k, (Q i).1.1) + (∑ j : Fin (Module.finrank ℂ H - k), (R j).1.1) = 1 := by
  let S : StarProj H := projISupS (fun i ↦ (Q i).1)
  have hS_sum : S.1 = ∑ i : Fin k, (Q i).1.1 :=
    IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero (fun i ↦ (Q i).1.2) horth
  have hS_rank : S.1.projRank = k := projRank_projISupS_rankOne_of_orth Q horth
  obtain ⟨Rraw, hRproj, hRrank, hRorth, hRsum⟩ := (projCompl S).2.exists_sum_rankOneProj
  have hSc_rank : (projCompl S).1.projRank = Module.finrank ℂ H - k := by
    rw [val_projCompl, S.2.projRank_one_sub, hS_rank]
  let e : Fin (Module.finrank ℂ H - k) ≃ Fin (projCompl S).1.projRank := finCongr hSc_rank.symm
  let R : Fin (Module.finrank ℂ H - k) → GrassmannProj H 1 :=
    fun j ↦ ⟨⟨Rraw (e j), hRproj (e j)⟩, hRrank (e j)⟩
  have hR_sum_eq : ∑ j : Fin (Module.finrank ℂ H - k), (R j).1.1 = (projCompl S).1 := by
    rw [hRsum]
    exact Fintype.sum_equiv e (fun j ↦ Rraw (e j)) Rraw (fun _ ↦ rfl)
  refine ⟨R, fun j₁ j₂ hj ↦ hRorth (e j₁) (e j₂) (e.injective.ne hj), fun i j ↦ ?_, ?_⟩
  · have hQi_le_S : (Q i).1 ≤ S := le_projISupS (fun r ↦ (Q r).1) i
    have hRj_le_Sc : (R j).1 ≤ projCompl S := by
      have hsum_le : (R j).1.1 ≤ (projCompl S).1 := by
        rw [← hR_sum_eq]
        exact Finset.single_le_sum (fun r _ ↦ (R r).1.2.nonneg) (Finset.mem_univ j)
      exact hsum_le
    have hSSc : S.1 * (projCompl S).1 = 0 := by
      rw [val_projCompl, mul_sub, mul_one, S.2.isIdempotentElem.eq, sub_self]
    have hle1 : (Q i).1.1 ≤ 1 - (projCompl S).1 :=
      (S.2.mul_eq_zero_iff_le_one_sub (projCompl S).2).mp hSSc |>.trans'
        (starProj_le_iff.mp hQi_le_S)
    have hle2 : 1 - (projCompl S).1 ≤ 1 - (R j).1.1 :=
      sub_le_sub_left (starProj_le_iff.mp hRj_le_Sc) 1
    exact ((Q i).1.2.mul_eq_zero_iff_le_one_sub (R j).1.2).mpr (hle1.trans hle2)
  · rw [← hS_sum, hR_sum_eq, val_projCompl, add_sub_cancel]

private lemma finrank_iSup_projRange_le_sum [FiniteDimensional ℂ H] :
    ∀ {m : ℕ} (R : Fin m → GrassmannProj H 1),
      Module.finrank ℂ ↥(⨆ j : Fin m, (R j).1.1.projRange) ≤ m
  | 0, _ => by simp
  | m + 1, R => by
    let R₀ : Fin m → GrassmannProj H 1 := fun i ↦ R i.castSucc
    have ih := finrank_iSup_projRange_le_sum R₀
    have hsplit : (⨆ j : Fin (m + 1), (R j).1.1.projRange) =
        (⨆ i : Fin m, (R₀ i).1.1.projRange) ⊔ (R (Fin.last m)).1.1.projRange := by
      refine le_antisymm (iSup_le fun j ↦ Fin.lastCases le_sup_right
        (fun i ↦ le_trans (le_iSup (fun k : Fin m ↦ (R₀ k).1.1.projRange) i) le_sup_left) j) ?_
      exact sup_le (iSup_le fun i ↦ le_iSup (fun j ↦ (R j).1.1.projRange) i.castSucc)
        (le_iSup (fun j ↦ (R j).1.1.projRange) (Fin.last m))
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq
      (⨆ i : Fin m, (R₀ i).1.1.projRange) (R (Fin.last m)).1.1.projRange
    have hlast : Module.finrank ℂ (R (Fin.last m)).1.1.projRange = 1 := (R (Fin.last m)).2
    rw [hsplit]
    omega

private lemma finrank_range_add_lt_of_rank_one_ker [FiniteDimensional ℂ H]
    {A : H →L[ℂ] H} {W : Submodule ℂ H} (hW_orth : ∀ v ∈ Wᗮ, A v = 0)
    (hW_dim : Module.finrank ℂ W ≤ 2) {ξ : H} (hξ0 : ξ ≠ 0) (hξW : ξ ∈ W) (hAξ : A ξ = 0)
    {m : ℕ} (hm : m + 1 < Module.finrank ℂ H) (R : Fin m → GrassmannProj H 1) :
    Module.finrank ℂ (LinearMap.range (A + ∑ j : Fin m, (R j).1.1).toLinearMap) <
      Module.finrank ℂ H := by
  have hrange_A_le :
      LinearMap.range A.toLinearMap ≤ LinearMap.range (A.toLinearMap.domRestrict W) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := W.exists_add_mem_mem_orthogonal x
    refine ⟨⟨u, hu⟩, ?_⟩
    simp only [LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe, map_add, hW_orth v hv,
      add_zero]
  have hker_pos : 1 ≤ Module.finrank ℂ (LinearMap.ker (A.toLinearMap.domRestrict W)) := by
    have hmem : (⟨ξ, hξW⟩ : W) ∈ LinearMap.ker (A.toLinearMap.domRestrict W) := by
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe]
      exact hAξ
    have hne0 : (⟨ξ, hξW⟩ : W) ≠ 0 := fun h ↦ hξ0 (congrArg Subtype.val h)
    have hspan_le : (ℂ ∙ (⟨ξ, hξW⟩ : W)) ≤ LinearMap.ker (A.toLinearMap.domRestrict W) :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr hmem
    have hd := Submodule.finrank_mono hspan_le
    rwa [finrank_span_singleton hne0] at hd
  have hrk_null := LinearMap.finrank_range_add_finrank_ker (A.toLinearMap.domRestrict W)
  have hA_dim : Module.finrank ℂ (LinearMap.range A.toLinearMap) ≤ 1 := by
    have hle := Submodule.finrank_mono hrange_A_le; omega
  have htotal_le : LinearMap.range (A + ∑ j : Fin m, (R j).1.1).toLinearMap ≤
      LinearMap.range A.toLinearMap ⊔ ⨆ j : Fin m, (R j).1.1.projRange := by
    rintro _ ⟨x, rfl⟩
    rw [ContinuousLinearMap.coe_coe, add_apply, sum_apply]
    refine Submodule.add_mem_sup ⟨x, rfl⟩ (Submodule.sum_mem _ fun j _ ↦ ?_)
    exact Submodule.mem_iSup_of_mem j ⟨x, rfl⟩
  have hsum_dim := finrank_iSup_projRange_le_sum R
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.toLinearMap) (⨆ j : Fin m, (R j).1.1.projRange)
  have hle_fin := Submodule.finrank_mono htotal_le
  omega

/-- Orthogonality preservation for `(n + 1)`-tuple rank-one joint-spectrum shrinking maps: if `3
≤ n = Module.finrank ℂ H` and
`ϕ : GrassmannProj H 1 → GrassmannProj H 1` is surjective and shrinks `(n + 1)`-tuple rank-one
joint spectra, then `P.1.1 * Q.1.1 = 0 → (ϕ P).1.1 * (ϕ Q).1.1 = 0`. -/
theorem preserves_orthogonality_of_isJointSpectrumShrinkingRankOne_succ
    (hn : 3 ≤ Module.finrank ℂ H) {ϕ : GrassmannProj H 1 → GrassmannProj H 1}
    (hsurj : Function.Surjective ϕ)
    (hϕ : IsJointSpectrumShrinkingRankOne (Module.finrank ℂ H + 1) ϕ)
    {P Q : GrassmannProj H 1} (hPQ : P.1.1 * Q.1.1 = 0) :
    (ϕ P).1.1 * (ϕ Q).1.1 = 0 := by
  have : FiniteDimensional ℂ H := Module.finite_of_finrank_pos (by omega)
  set n := Module.finrank ℂ H
  have hφn : IsJointSpectrumShrinkingRankOne n ϕ := hϕ.mono (Nat.le_succ n)
  have hbij : Function.Bijective ϕ := bijective_of_isJointSpectrumShrinkingRankOne hsurj hφn
  let eϕ : GrassmannProj H 1 ≃ GrassmannProj H 1 := Equiv.ofBijective ϕ hbij
  by_contra hne
  have hne' : (ϕ Q).1.1 * (ϕ P).1.1 ≠ 0 := fun h0 ↦
    hne (((ϕ P).1.2.mul_eq_zero_iff_comm (ϕ Q).1.2).mpr h0)
  have hex : ∃ η : H, (ϕ Q).1.1 ((ϕ P).1.1 η) ≠ 0 := by
    by_contra hall; push Not at hall; exact hne' (ContinuousLinearMap.ext hall)
  obtain ⟨η, hη⟩ := hex
  set u : H := (ϕ P).1.1 η
  have hu_ne : u ≠ 0 := fun hu0 ↦ hη (by rw [hu0, map_zero])
  have hunorm_ne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu_ne)
  set ξ : H := (‖u‖ : ℂ)⁻¹ • u
  have hPu : (ϕ P).1.1 u = u := by
    change ((ϕ P).1.1 * (ϕ P).1.1) η = (ϕ P).1.1 η
    rw [(ϕ P).1.2.isIdempotentElem.eq]
  have hPξ : (ϕ P).1.1 ξ = ξ := by rw [map_smul, hPu]
  have hξ_norm : ‖ξ‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ_norm; norm_num at hξ_norm
  have hQξ_ne : (ϕ Q).1.1 ξ ≠ 0 := by
    rw [map_smul]; exact smul_ne_zero (inv_ne_zero hunorm_ne) hη
  set c : ℝ := ‖(ϕ Q).1.1 ξ‖
  have hc_pos : 0 < c := norm_pos_iff.mpr hQξ_ne
  have hξξ : ⟪ξ, ξ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hξ_norm]; simp
  have hQξ_ξ : ⟪(ϕ Q).1.1 ξ, ξ⟫_ℂ = (c : ℂ) ^ 2 := (ϕ Q).1.2.inner_apply_self ξ
  have hξ_Qξ : ⟪ξ, (ϕ Q).1.1 ξ⟫_ℂ = (c : ℂ) ^ 2 := by
    rw [← inner_conj_symm, hQξ_ξ, map_pow, Complex.conj_ofReal]
  have hQξ_Qξ : ⟪(ϕ Q).1.1 ξ, (ϕ Q).1.1 ξ⟫_ℂ = (c : ℂ) ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; rfl
  set w : H := ξ + (ϕ Q).1.1 ξ
  have hw_ξ : ⟪w, ξ⟫_ℂ = 1 + (c : ℂ) ^ 2 := by rw [inner_add_left, hξξ, hQξ_ξ]
  have hw_norm_sq : ((‖w‖ : ℂ) ^ 2) = 1 + 3 * (c : ℂ) ^ 2 := by
    have hww : ⟪w, w⟫_ℂ = ((‖w‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K w
    rw [← hww]
    simp only [w, inner_add_left, inner_add_right, hξξ, hξ_Qξ, hQξ_ξ, hQξ_Qξ]
    ring
  have h1c_pos : (0 : ℝ) < 1 + c ^ 2 := by positivity
  have h13c_pos : (0 : ℝ) < 1 + 3 * c ^ 2 := by positivity
  have h1c_ne : (1 : ℂ) + (c : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1c_pos.ne'
  have h13c_ne : (1 : ℂ) + 3 * (c : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h13c_pos.ne'
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    rw [hw0, norm_zero, Complex.ofReal_zero] at hw_norm_sq
    norm_num at hw_norm_sq
    exact h13c_ne hw_norm_sq.symm
  set R : GrassmannProj H 1 := rankOneGrassmannProj w hw_ne
  have hRξ : R.1.1 ξ = ((1 + (c : ℂ) ^ 2) / (1 + 3 * (c : ℂ) ^ 2)) • w := by
    rw [val_rankOneGrassmannProj, val_rankOneStarProj,
      ContinuousLinearMap.spanSingletonProj_apply, hw_ξ, hw_norm_sq]
  set t : ℂ := (1 + 3 * (c : ℂ) ^ 2) / (1 + (c : ℂ) ^ 2)
  have htRξ : t • R.1.1 ξ = w := by
    rw [hRξ, smul_smul]
    have hmul : t * ((1 + (c : ℂ) ^ 2) / (1 + 3 * (c : ℂ) ^ 2)) = 1 := by
      dsimp only [t]; field_simp [h1c_ne, h13c_ne]
    rw [hmul, one_smul]
  have ht_ne_one : t ≠ 1 := by
    intro ht1
    have hEq : (1 : ℂ) + 3 * (c : ℂ) ^ 2 = 1 + (c : ℂ) ^ 2 := (div_eq_one_iff_eq h1c_ne).mp ht1
    have hc0 : (c : ℂ) = 0 := by
      have h2 : (2 : ℂ) * (c : ℂ) ^ 2 = 0 := by linear_combination hEq
      rcases mul_eq_zero.mp h2 with h20 | hsq
      · norm_num at h20
      · exact sq_eq_zero_iff.mp hsq
    exact hc_pos.ne' (Complex.ofReal_eq_zero.mp hc0)
  set R₀ : GrassmannProj H 1 := eϕ.symm R
  have hφR₀ : ϕ R₀ = R := eϕ.apply_symm_apply R
  let PQ2 : Fin 2 → GrassmannProj H 1 := ![P, Q]
  have hPQ2_orth : ∀ i j : Fin 2, i ≠ j → (PQ2 i).1.1 * (PQ2 j).1.1 = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [PQ2, (P.1.2.mul_eq_zero_iff_comm Q.1.2).mp hPQ]
  obtain ⟨Pext, _, _, hPext_sum⟩ := exists_orth_rankOne_extension PQ2 hPQ2_orth
  let T : Fin (n + 1) → GrassmannProj H 1 := fun idx ↦
    if h0 : idx.1 = 0 then P
    else if h1 : idx.1 = 1 then Q
    else if h2 : idx.1 = 2 then R₀
    else Pext ⟨idx.1 - 3, by omega⟩
  let d : Fin (n + 1) → ℂ := fun idx ↦
    if idx.1 = 2 then -t else 1
  have hT0 : T ⟨0, by omega⟩ = P := by simp [T]
  have hT1 : T ⟨1, by omega⟩ = Q := by simp [T]
  have hT2 : T ⟨2, by omega⟩ = R₀ := by simp [T]
  have hTtail : ∀ j : Fin (n - 2), T ⟨j.1 + 3, by omega⟩ = Pext j := fun j ↦ by
    have h1 : j.1 + 3 ≠ 1 := by omega
    have h2 : j.1 + 3 ≠ 2 := by omega
    simp [T, h1, h2]
  have hsum_split : ∀ (F : Fin (n + 1) → H →L[ℂ] H),
      ∑ idx : Fin (n + 1), d idx • F idx =
        F ⟨0, by omega⟩ + F ⟨1, by omega⟩ - t • F ⟨2, by omega⟩ +
          ∑ j : Fin (n - 2), F ⟨j.1 + 3, by omega⟩ := by
    intro F
    let g : Fin 3 ⊕ Fin (n - 2) ≃ Fin (n + 1) :=
      finSumFinEquiv.trans (finCongr (by omega))
    rw [← Fintype.sum_equiv g (fun s ↦ d (g s) • F (g s)) (fun idx ↦ d idx • F idx) (fun _ ↦ rfl),
      Fintype.sum_sum_type, Fin.sum_univ_three]
    have hg0 : g (Sum.inl 0) = ⟨0, by omega⟩ := by ext; simp [g, finSumFinEquiv]
    have hg1 : g (Sum.inl 1) = ⟨1, by omega⟩ := by ext; simp [g, finSumFinEquiv]
    have hg2 : g (Sum.inl 2) = ⟨2, by omega⟩ := by ext; simp [g, finSumFinEquiv]
    have hgr : ∀ j : Fin (n - 2), g (Sum.inr j) = ⟨j.1 + 3, by omega⟩ := fun j ↦ by
      ext; simp [g, finSumFinEquiv]; omega
    simp only [hg0, hg1, hg2, hgr, d, ↓reduceIte, OfNat.one_ne_ofNat,
      OfNat.zero_ne_ofNat, one_smul, neg_smul, sub_eq_add_neg, add_assoc]
    congr 1; congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 + 3 ≠ 2 := by omega
    simp [hj]
  have hsum_src : ∑ idx : Fin (n + 1), d idx • (T idx).1.1 = 1 - t • R₀.1.1 := by
    rw [hsum_split, hT0, hT1, hT2]
    simp only [hTtail]
    have hPQ_sum : ∑ i : Fin 2, (PQ2 i).1.1 = P.1.1 + Q.1.1 := Fin.sum_univ_two _
    rw [hPQ_sum] at hPext_sum
    calc
      P.1.1 + Q.1.1 - t • R₀.1.1 + ∑ j : Fin (n - 2), (Pext j).1.1
          = (P.1.1 + Q.1.1 + ∑ j : Fin (n - 2), (Pext j).1.1) - t • R₀.1.1 := by abel
      _ = 1 - t • R₀.1.1 := by rw [hPext_sum]
  set A : H →L[ℂ] H := (ϕ P).1.1 + (ϕ Q).1.1 - t • R.1.1
  have hsum_img : ∑ idx : Fin (n + 1), d idx • (ϕ (T idx)).1.1 =
      A + ∑ j : Fin (n - 2), (ϕ (Pext j)).1.1 := by
    rw [hsum_split, hT0, hT1, hT2, hφR₀]
    simp only [hTtail, A]
  set W : Submodule ℂ H := (ϕ P).1.1.projRange ⊔ (ϕ Q).1.1.projRange
  have hξW : ξ ∈ W := Submodule.mem_sup_left ⟨(‖u‖ : ℂ)⁻¹ • η, by simp [ξ, u]⟩
  have hwW : w ∈ W := Submodule.add_mem _ hξW (Submodule.mem_sup_right ⟨ξ, rfl⟩)
  have hR_le_W : R.1.1.projRange ≤ W := by
    rw [val_rankOneGrassmannProj, val_rankOneStarProj,
      ContinuousLinearMap.projRange_spanSingletonProj, Submodule.span_singleton_le_iff_mem]
    exact hwW
  have hW_orth : ∀ v ∈ Wᗮ, A v = 0 := fun v hv ↦ by
    have hvP : (ϕ P).1.1 v = 0 :=
      ((ϕ P).1.2.apply_eq_zero_iff v).mpr (Submodule.orthogonal_le le_sup_left hv)
    have hvQ : (ϕ Q).1.1 v = 0 :=
      ((ϕ Q).1.2.apply_eq_zero_iff v).mpr (Submodule.orthogonal_le le_sup_right hv)
    have hvR : R.1.1 v = 0 :=
      (R.1.2.apply_eq_zero_iff v).mpr (Submodule.orthogonal_le hR_le_W hv)
    simp [A, hvP, hvQ, hvR]
  have hW_dim : Module.finrank ℂ W ≤ 2 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq
      (ϕ P).1.1.projRange (ϕ Q).1.1.projRange
    rw [← ContinuousLinearMap.projRank_def, ← ContinuousLinearMap.projRank_def,
      (ϕ P).2, (ϕ Q).2] at hmod
    change Module.finrank ℂ ↥((ϕ P).1.1.projRange ⊔ (ϕ Q).1.1.projRange) ≤ 2
    omega
  have hAξ : A ξ = 0 := by
    simp only [A, sub_apply, add_apply, smul_apply, hPξ, htRξ]
    exact sub_self w
  have hd_mem : d ∈ Algebra.jointSpectrum ℂ (fun idx ↦ (ϕ (T idx)).1.1) := by
    rw [Algebra.mem_jointSpectrum_iff, hsum_img]
    intro hunit
    obtain ⟨u, hu⟩ := hunit
    have htop : LinearMap.range (A + ∑ j : Fin (n - 2), (ϕ (Pext j)).1.1).toLinearMap = ⊤ := by
      rw [eq_top_iff]
      intro y _
      refine ⟨((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) y, ?_⟩
      rw [← hu]
      change ((u : H →L[ℂ] H) * (u⁻¹ : (H →L[ℂ] H)ˣ)) y = y
      simp
    have hlt := finrank_range_add_lt_of_rank_one_ker hW_orth hW_dim hξ_ne hξW hAξ
      (by omega : (n - 2) + 1 < n) (fun j ↦ ϕ (Pext j))
    rw [htop, finrank_top] at hlt
    exact Nat.lt_irrefl n hlt
  have hd_mem' := hϕ T hd_mem
  rw [Algebra.mem_jointSpectrum_iff, hsum_src] at hd_mem'
  exact hd_mem' (isUnit_one_sub_smul_starProj R₀.1 ht_ne_one)

/-- Order preservation on orthogonal rank-one families (`\label{lem 4.11}`, part 1): if
`3 ≤ n = Module.finrank ℂ H`, `ϕ` is surjective and shrinks `(n + 1)`-tuple rank-one joint
spectra, `Q : Fin k → GrassmannProj H 1` are pairwise orthogonal, and `P.1 ≤ ∑ i, (Q i).1`, then
`(ϕ P).1 ≤ ∑ i, (ϕ (Q i)).1`. -/
theorem le_sum_map_of_isJointSpectrumShrinkingRankOne_succ
    (hn : 3 ≤ Module.finrank ℂ H) {ϕ : GrassmannProj H 1 → GrassmannProj H 1}
    (hsurj : Function.Surjective ϕ)
    (hϕ : IsJointSpectrumShrinkingRankOne (Module.finrank ℂ H + 1) ϕ)
    {k : ℕ} (Q : Fin k → GrassmannProj H 1)
    (horth : ∀ i j : Fin k, i ≠ j → (Q i).1.1 * (Q j).1.1 = 0)
    {P : GrassmannProj H 1} (hle : P.1.1 ≤ ∑ i : Fin k, (Q i).1.1) :
    (ϕ P).1.1 ≤ ∑ i : Fin k, (ϕ (Q i)).1.1 := by
  have : FiniteDimensional ℂ H := Module.finite_of_finrank_pos (by omega)
  set n := Module.finrank ℂ H
  have hφn : IsJointSpectrumShrinkingRankOne n ϕ := hϕ.mono (Nat.le_succ n)
  have hk_le : k ≤ n := by
    have hr_sum : (∑ i : Fin k, (Q i).1.1).projRank = k := by
      rw [← IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero (fun i ↦ (Q i).1.2) horth]
      exact projRank_projISupS_rankOne_of_orth Q horth
    have hle_n := ContinuousLinearMap.projRank_le_finrank (∑ i : Fin k, (Q i).1.1)
    omega
  obtain ⟨R, hR_orth, hQR_orth, hQR_sum⟩ := exists_orth_rankOne_extension Q horth
  have hP_orth_R : ∀ j : Fin (n - k), P.1.1 * (R j).1.1 = 0 := fun j ↦ by
    have hle_compl : P.1.1 ≤ 1 - (R j).1.1 := by
      have hRj_le : (R j).1.1 ≤ ∑ r : Fin (n - k), (R r).1.1 :=
        Finset.single_le_sum (fun r _ ↦ (R r).1.2.nonneg) (Finset.mem_univ j)
      have hsum_eq : ∑ i : Fin k, (Q i).1.1 = 1 - ∑ r : Fin (n - k), (R r).1.1 :=
        eq_sub_of_add_eq hQR_sum
      exact hle.trans (hsum_eq.le.trans (sub_le_sub_left hRj_le 1))
    exact (P.1.2.mul_eq_zero_iff_le_one_sub (R j).1.2).mpr hle_compl
  have hφQ_orth : ∀ i j : Fin k, i ≠ j → (ϕ (Q i)).1.1 * (ϕ (Q j)).1.1 = 0 :=
    fun i j hij ↦ preserves_orthogonality_of_isJointSpectrumShrinkingRankOne_succ hn hsurj hϕ
      (horth i j hij)
  have hφR_orth : ∀ i j : Fin (n - k), i ≠ j → (ϕ (R i)).1.1 * (ϕ (R j)).1.1 = 0 :=
    fun i j hij ↦ preserves_orthogonality_of_isJointSpectrumShrinkingRankOne_succ hn hsurj hϕ
      (hR_orth i j hij)
  have hφQR_orth : ∀ (i : Fin k) (j : Fin (n - k)), (ϕ (Q i)).1.1 * (ϕ (R j)).1.1 = 0 :=
    fun i j ↦ preserves_orthogonality_of_isJointSpectrumShrinkingRankOne_succ hn hsurj hϕ
      (hQR_orth i j)
  have hφP_orth_R : ∀ j : Fin (n - k), (ϕ P).1.1 * (ϕ (R j)).1.1 = 0 :=
    fun j ↦ preserves_orthogonality_of_isJointSpectrumShrinkingRankOne_succ hn hsurj hϕ
      (hP_orth_R j)
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega))
  let QR : Fin n → GrassmannProj H 1 := fun r ↦ Sum.elim Q R (e.symm r)
  have hQR_tot_orth : ∀ r₁ r₂ : Fin n, r₁ ≠ r₂ → (QR r₁).1.1 * (QR r₂).1.1 = 0 := by
    intro r₁ r₂ hr
    have hne_s : e.symm r₁ ≠ e.symm r₂ := e.symm.injective.ne hr
    dsimp only [QR]
    rcases h1 : e.symm r₁ with i₁ | j₁ <;> rcases h2 : e.symm r₂ with i₂ | j₂
    · exact horth i₁ i₂ fun h ↦ hne_s (by rw [h1, h2, h])
    · exact hQR_orth i₁ j₂
    · exact ((Q i₂).1.2.mul_eq_zero_iff_comm (R j₁).1.2).mp (hQR_orth i₂ j₁)
    · exact hR_orth j₁ j₂ fun h ↦ hne_s (by rw [h1, h2, h])
  have hQR_sup1 : projISupS (fun r ↦ (QR r).1) = 1 := by
    rw [starProj_ext_projRange, val_projISupS,
      IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero
        (fun r ↦ (QR r).1.2) hQR_tot_orth]
    rw [← Fintype.sum_equiv e (fun s ↦ (Sum.elim Q R s).1.1) (fun r ↦ (QR r).1.1)
      (fun s ↦ by simp [QR]), Fintype.sum_sum_type]
    change (∑ i : Fin k, (Q i).1.1 + ∑ j : Fin (n - k), (R j).1.1).projRange =
      (1 : StarProj H).1.projRange
    rw [hQR_sum]; rfl
  have hφQR_sup1 := projISupS_map_eq_one_of_isJointSpectrumShrinkingRankOne hφn hQR_sup1
  have hφQR_tot_orth : ∀ r₁ r₂ : Fin n, r₁ ≠ r₂ → (ϕ (QR r₁)).1.1 * (ϕ (QR r₂)).1.1 = 0 :=
    fun r₁ r₂ hr ↦ preserves_orthogonality_of_isJointSpectrumShrinkingRankOne_succ hn hsurj hϕ
      (hQR_tot_orth r₁ r₂ hr)
  have hφQR_sum1 : (∑ i : Fin k, (ϕ (Q i)).1.1) + (∑ j : Fin (n - k), (ϕ (R j)).1.1) = 1 := by
    have h1 := congrArg Subtype.val hφQR_sup1
    rw [val_projISupS, IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero
      (fun r ↦ (ϕ (QR r)).1.2) hφQR_tot_orth, val_one_starProj] at h1
    rw [← Fintype.sum_equiv e (fun s ↦ (ϕ (Sum.elim Q R s)).1.1) (fun r ↦ (ϕ (QR r)).1.1)
      (fun s ↦ by simp [QR]), Fintype.sum_sum_type] at h1
    exact h1
  have hφP_orth_sumR : (ϕ P).1.1 * (∑ j : Fin (n - k), (ϕ (R j)).1.1) = 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun j _ ↦ hφP_orth_R j
  have hsumR_proj : IsStarProjection (∑ j : Fin (n - k), (ϕ (R j)).1.1) := by
    rw [← IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero
      (fun j ↦ (ϕ (R j)).1.2) hφR_orth]
    exact ContinuousLinearMap.projISup_isStarProjection _
  have hle_sub := ((ϕ P).1.2.mul_eq_zero_iff_le_one_sub hsumR_proj).mp hφP_orth_sumR
  rwa [← eq_sub_of_add_eq hφQR_sum1] at hle_sub

/-- Preservation of equal orthogonal rank-one sums (`\label{lem 4.11}`, part 2). -/
theorem sum_map_eq_of_isJointSpectrumShrinkingRankOne_succ
    (hn : 3 ≤ Module.finrank ℂ H) {ϕ : GrassmannProj H 1 → GrassmannProj H 1}
    (hsurj : Function.Surjective ϕ)
    (hϕ : IsJointSpectrumShrinkingRankOne (Module.finrank ℂ H + 1) ϕ)
    {k : ℕ} (Q R : Fin k → GrassmannProj H 1)
    (horthQ : ∀ i j : Fin k, i ≠ j → (Q i).1.1 * (Q j).1.1 = 0)
    (horthR : ∀ i j : Fin k, i ≠ j → (R i).1.1 * (R j).1.1 = 0)
    (hsum : ∑ i : Fin k, (Q i).1.1 = ∑ i : Fin k, (R i).1.1) :
    ∑ i : Fin k, (ϕ (Q i)).1.1 = ∑ i : Fin k, (ϕ (R i)).1.1 := by
  have : FiniteDimensional ℂ H := Module.finite_of_finrank_pos (by omega)
  have hφQ_orth : ∀ i j : Fin k, i ≠ j → (ϕ (Q i)).1.1 * (ϕ (Q j)).1.1 = 0 :=
    fun i j hij ↦ preserves_orthogonality_of_isJointSpectrumShrinkingRankOne_succ hn hsurj hϕ
      (horthQ i j hij)
  have hφR_orth : ∀ i j : Fin k, i ≠ j → (ϕ (R i)).1.1 * (ϕ (R j)).1.1 = 0 :=
    fun i j hij ↦ preserves_orthogonality_of_isJointSpectrumShrinkingRankOne_succ hn hsurj hϕ
      (horthR i j hij)
  have hφQ_proj : IsStarProjection (∑ i : Fin k, (ϕ (Q i)).1.1) := by
    rw [← IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero
      (fun i ↦ (ϕ (Q i)).1.2) hφQ_orth]
    exact ContinuousLinearMap.projISup_isStarProjection _
  have hφR_proj : IsStarProjection (∑ i : Fin k, (ϕ (R i)).1.1) := by
    rw [← IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero
      (fun i ↦ (ϕ (R i)).1.2) hφR_orth]
    exact ContinuousLinearMap.projISup_isStarProjection _
  refine le_antisymm ?_ ?_
  · rw [← IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero (fun i ↦ (ϕ (Q i)).1.2) hφQ_orth,
      IsStarProjection.projISup_le_iff (fun i ↦ (ϕ (Q i)).1.2) hφR_proj]
    intro i
    refine le_sum_map_of_isJointSpectrumShrinkingRankOne_succ hn hsurj hϕ R horthR ?_
    rw [← hsum]
    exact Finset.single_le_sum (fun r _ ↦ (Q r).1.2.nonneg) (Finset.mem_univ i)
  · rw [← IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero (fun i ↦ (ϕ (R i)).1.2) hφR_orth,
      IsStarProjection.projISup_le_iff (fun i ↦ (ϕ (R i)).1.2) hφQ_proj]
    intro i
    refine le_sum_map_of_isJointSpectrumShrinkingRankOne_succ hn hsurj hϕ Q horthQ ?_
    rw [hsum]
    exact Finset.single_le_sum (fun r _ ↦ (R r).1.2.nonneg) (Finset.mem_univ i)

/-! ### Part 3: Theorem 1.4 for rank-one projections -/

private noncomputable def orthRankOneExtension [FiniteDimensional ℂ H]
    (ϕ : GrassmannProj H 1 → GrassmannProj H 1) (P : StarProj H) : StarProj H :=
  let h := P.2.exists_sum_rankOneProj
  let Qraw := Classical.choose h
  let hspec := Classical.choose_spec h
  let Q : Fin P.1.projRank → GrassmannProj H 1 := fun i ↦ ⟨⟨Qraw i, hspec.1 i⟩, hspec.2.1 i⟩
  projISupS (fun i ↦ (ϕ (Q i)).1)

private lemma orthRankOneExtension_eq_sum [FiniteDimensional ℂ H]
    (hn : 3 ≤ Module.finrank ℂ H) {ϕ : GrassmannProj H 1 → GrassmannProj H 1}
    (hsurj : Function.Surjective ϕ)
    (hϕ : IsJointSpectrumShrinkingRankOne (Module.finrank ℂ H + 1) ϕ)
    {k : ℕ} (R : Fin k → GrassmannProj H 1)
    (horth : ∀ i j : Fin k, i ≠ j → (R i).1.1 * (R j).1.1 = 0)
    {P : StarProj H} (hP : P.1 = ∑ i : Fin k, (R i).1.1) :
    (orthRankOneExtension ϕ P).1 = ∑ i : Fin k, (ϕ (R i)).1.1 := by
  dsimp only [orthRankOneExtension]
  let h := P.2.exists_sum_rankOneProj
  let Qraw := Classical.choose h
  let hspec := Classical.choose_spec h
  let Q : Fin P.1.projRank → GrassmannProj H 1 := fun i ↦ ⟨⟨Qraw i, hspec.1 i⟩, hspec.2.1 i⟩
  have hQ_orth : ∀ i j : Fin P.1.projRank, i ≠ j → (Q i).1.1 * (Q j).1.1 = 0 := hspec.2.2.1
  have hφQ_orth : ∀ i j : Fin P.1.projRank, i ≠ j → (ϕ (Q i)).1.1 * (ϕ (Q j)).1.1 = 0 :=
    fun i j hij ↦ preserves_orthogonality_of_isJointSpectrumShrinkingRankOne_succ hn hsurj hϕ
      (hQ_orth i j hij)
  rw [val_projISupS, IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero
    (fun i ↦ (ϕ (Q i)).1.2) hφQ_orth]
  have hrk_eq : P.1.projRank = k := by
    rw [hP, ← IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero (fun i ↦ (R i).1.2) horth]
    exact projRank_projISupS_rankOne_of_orth R horth
  let e : Fin k ≃ Fin P.1.projRank := finCongr hrk_eq.symm
  let Q' : Fin k → GrassmannProj H 1 := fun i ↦ Q (e i)
  have hQ'_orth : ∀ i j : Fin k, i ≠ j → (Q' i).1.1 * (Q' j).1.1 = 0 :=
    fun i j hij ↦ hQ_orth (e i) (e j) (e.injective.ne hij)
  have hsum_eq : ∑ i : Fin k, (Q' i).1.1 = ∑ i : Fin k, (R i).1.1 := by
    rw [← hP, hspec.2.2.2]
    exact Fintype.sum_equiv e (fun i ↦ Qraw (e i)) Qraw (fun _ ↦ rfl)
  rw [← Fintype.sum_equiv e (fun i ↦ (ϕ (Q' i)).1.1) (fun j ↦ (ϕ (Q j)).1.1) (fun _ ↦ rfl)]
  exact sum_map_eq_of_isJointSpectrumShrinkingRankOne_succ hn hsurj hϕ Q' R hQ'_orth horth
    hsum_eq

/-- Main rigidity characterization of surjective maps `ϕ : GrassmannProj H 1 → GrassmannProj H 1`
shrinking or preserving the joint spectrum of `k ≥ n + 1` rank-one projections
(`3 ≤ n = Module.finrank ℂ H`): all five conditions are equivalent, and any
such map is implemented by unitary conjugation `P ↦ U^* P U` or antiunitary conjugation
`P ↦ U^* P U`. -/
theorem tfae_rankOne_more_of_surjective_finrank_ge_three (hn : 3 ≤ Module.finrank ℂ H)
    {ϕ : GrassmannProj H 1 → GrassmannProj H 1} (hsurj : Function.Surjective ϕ) :
    [ ∃ k₀ ≥ Module.finrank ℂ H + 1, IsJointSpectrumShrinkingRankOne k₀ ϕ,
      ∃ k₀ ≥ Module.finrank ℂ H + 1, IsJointSpectrumPreservingRankOne k₀ ϕ,
      ∀ k ≥ Module.finrank ℂ H + 1, IsJointSpectrumShrinkingRankOne k ϕ,
      ∀ k ≥ Module.finrank ℂ H + 1, IsJointSpectrumPreservingRankOne k ϕ,
      (∃ U : H ≃ₗᵢ[ℂ] H,
          ∀ P : GrassmannProj H 1, (ϕ P).1.1 = ContinuousLinearMap.unitaryStarConj U P.1.1) ∨
        (∃ U : H ≃ₗᵢ⋆[ℂ] H,
          ∀ P : GrassmannProj H 1,
            (ϕ P).1.1 = ContinuousLinearMap.antiunitaryConj U P.1.1) ].TFAE := by
  have : FiniteDimensional ℂ H := Module.finite_of_finrank_pos (by omega)
  set n := Module.finrank ℂ H
  tfae_have 5 → 4 := by
    rintro (⟨U, hU⟩ | ⟨U, hU⟩) k _ P
    · have hEq : ϕ = unitaryConjGrassmannProj U :=
        funext fun Q ↦ grassmannProj_ext (hU Q)
      rw [hEq]; exact isJointSpectrumPreservingRankOne_unitaryConjGrassmannProj k U P
    · have hEq : ϕ = antiunitaryConjGrassmannProj U :=
        funext fun Q ↦ grassmannProj_ext (hU Q)
      rw [hEq]; exact isJointSpectrumPreservingRankOne_antiunitaryConjGrassmannProj k U P
  tfae_have 4 → 3 := fun h4 k hk ↦ (h4 k hk).isJointSpectrumShrinkingRankOne
  tfae_have 3 → 1 := fun h3 ↦ ⟨n + 1, le_rfl, h3 (n + 1) le_rfl⟩
  tfae_have 4 → 2 := fun h4 ↦ ⟨n + 1, le_rfl, h4 (n + 1) le_rfl⟩
  tfae_have 2 → 1 := by rintro ⟨k₀, hk₀, h2⟩; exact ⟨k₀, hk₀, h2.isJointSpectrumShrinkingRankOne⟩
  tfae_have 1 → 5 := by
    rintro ⟨k₀, hk₀, h1⟩
    have hφ_succ : IsJointSpectrumShrinkingRankOne (n + 1) ϕ := h1.mono hk₀
    have hφn : IsJointSpectrumShrinkingRankOne n ϕ := hφ_succ.mono (Nat.le_succ n)
    have hbij_ϕ : Function.Bijective ϕ := bijective_of_isJointSpectrumShrinkingRankOne hsurj hφn
    let eϕ : GrassmannProj H 1 ≃ GrassmannProj H 1 := Equiv.ofBijective ϕ hbij_ϕ
    let Ψ : StarProj H → StarProj H := orthRankOneExtension ϕ
    have hΨ_rankOne : ∀ P : GrassmannProj H 1, Ψ P.1 = (ϕ P).1 := fun P ↦ starProj_ext <| by
      have h1P : P.1.1 = ∑ _ : Fin 1, P.1.1 := by simp
      have h := orthRankOneExtension_eq_sum hn hsurj hφ_succ (fun _ : Fin 1 ↦ P)
        (fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))) h1P
      simpa using h
    have hΨ_rank : ∀ P : StarProj H, (Ψ P).1.projRank = P.1.projRank := by
      intro P
      obtain ⟨Qraw, hQproj, hQrank, hQorth, hPsum⟩ := P.2.exists_sum_rankOneProj
      let Q : Fin P.1.projRank → GrassmannProj H 1 := fun i ↦ ⟨⟨Qraw i, hQproj i⟩, hQrank i⟩
      have hφQ_orth : ∀ i j, i ≠ j → (ϕ (Q i)).1.1 * (ϕ (Q j)).1.1 = 0 :=
        fun i j hij ↦ preserves_orthogonality_of_isJointSpectrumShrinkingRankOne_succ hn hsurj
          hφ_succ (hQorth i j hij)
      have hΨP : (Ψ P).1 = ∑ i, (ϕ (Q i)).1.1 :=
        orthRankOneExtension_eq_sum hn hsurj hφ_succ Q hQorth hPsum
      rw [hΨP,
        ← IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero (fun i ↦ (ϕ (Q i)).1.2) hφQ_orth]
      exact projRank_projISupS_rankOne_of_orth (fun i ↦ ϕ (Q i)) hφQ_orth
    have hΨ_projISup : ∀ {m : ℕ} (E : Fin m → GrassmannProj H 1),
        Ψ (projISupS (fun i ↦ (E i).1)) = projISupS (fun i ↦ (ϕ (E i)).1) := by
      intro m E
      set P := projISupS (fun i ↦ (E i).1) with P_def
      obtain ⟨Qraw, hQproj, hQrank, hQorth, hPsum⟩ := P.2.exists_sum_rankOneProj
      let Q : Fin P.1.projRank → GrassmannProj H 1 := fun i ↦ ⟨⟨Qraw i, hQproj i⟩, hQrank i⟩
      have hΨP : (Ψ P).1 = ∑ j, (ϕ (Q j)).1.1 :=
        orthRankOneExtension_eq_sum hn hsurj hφ_succ Q hQorth hPsum
      have hle_sup : projISupS (fun i ↦ (ϕ (E i)).1) ≤ Ψ P := by
        rw [projISupS_le_iff]
        intro i
        rw [starProj_le_iff, hΨP]
        refine le_sum_map_of_isJointSpectrumShrinkingRankOne_succ hn hsurj hφ_succ Q hQorth ?_
        rw [← hPsum]
        exact starProj_le_iff.mp (le_projISupS (fun r ↦ (E r).1) i)
      have hr_le := projRank_le_projRank_projISupS_map_of_isJointSpectrumShrinkingRankOne hφn E
      rw [← P_def] at hr_le
      have hr_Ψ := hΨ_rank P
      have hr_sup_le : (projISupS (fun i ↦ (ϕ (E i)).1)).1.projRank ≤ (Ψ P).1.projRank :=
        Submodule.finrank_mono (starProj_le_iff_projRange_le.mp hle_sup)
      exact (eq_of_le_of_projRank_eq hle_sup (by omega)).symm
    have hΨ_surj : Function.Surjective Ψ := by
      intro R
      obtain ⟨Qraw, hQproj, hQrank, hQorth, hRsum⟩ := R.2.exists_sum_rankOneProj
      let Q : Fin R.1.projRank → GrassmannProj H 1 := fun i ↦ ⟨⟨Qraw i, hQproj i⟩, hQrank i⟩
      let E : Fin R.1.projRank → GrassmannProj H 1 := fun i ↦ eϕ.symm (Q i)
      refine ⟨projISupS (fun i ↦ (E i).1), ?_⟩
      rw [hΨ_projISup E, starProj_ext_projRange, val_projISupS,
        ContinuousLinearMap.projRange_projISup]
      have hR_sup : R = projISupS (fun i ↦ (Q i).1) := starProj_ext <|
        hRsum.trans (IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero hQproj hQorth).symm
      conv_rhs => rw [hR_sup, val_projISupS, ContinuousLinearMap.projRange_projISup]
      refine congrArg (iSup ·) (funext fun i ↦ ?_)
      exact congrArg (fun Z : GrassmannProj H 1 ↦ Z.1.1.projRange) (eϕ.apply_symm_apply (Q i))
    have hΨ_join : ∀ A B : StarProj H, Ψ (projJoinS A B) = projJoinS (Ψ A) (Ψ B) := by
      intro A B
      obtain ⟨QAraw, hQAproj, hQArank, hQAorth, hAsum⟩ := A.2.exists_sum_rankOneProj
      let EA : Fin A.1.projRank → GrassmannProj H 1 := fun i ↦ ⟨⟨QAraw i, hQAproj i⟩, hQArank i⟩
      have hA : A = projISupS (fun i ↦ (EA i).1) := starProj_ext <|
        hAsum.trans (IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero hQAproj hQAorth).symm
      obtain ⟨QBraw, hQBproj, hQBrank, hQBorth, hBsum⟩ := B.2.exists_sum_rankOneProj
      let EB : Fin B.1.projRank → GrassmannProj H 1 := fun i ↦ ⟨⟨QBraw i, hQBproj i⟩, hQBrank i⟩
      have hB : B = projISupS (fun i ↦ (EB i).1) := starProj_ext <|
        hBsum.trans (IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero hQBproj hQBorth).symm
      let ec : Fin A.1.projRank ⊕ Fin B.1.projRank ≃ Fin (A.1.projRank + B.1.projRank) :=
        finSumFinEquiv
      let E : Fin (A.1.projRank + B.1.projRank) → GrassmannProj H 1 :=
        fun r ↦ Sum.elim EA EB (ec.symm r)
      have hAB : projJoinS A B = projISupS (fun r ↦ (E r).1) := by
        rw [starProj_ext_projRange, val_projJoinS, ContinuousLinearMap.projRange_projJoin,
          congrArg (fun Z : StarProj H ↦ Z.1.projRange) hA,
          congrArg (fun Z : StarProj H ↦ Z.1.projRange) hB,
          val_projISupS, ContinuousLinearMap.projRange_projISup,
          val_projISupS, ContinuousLinearMap.projRange_projISup,
          val_projISupS, ContinuousLinearMap.projRange_projISup]
        exact (iSup_sum (f := fun s ↦ (Sum.elim EA EB s).1.1.projRange)).symm.trans
          (Equiv.iSup_comp ec.symm (g := fun s ↦ (Sum.elim EA EB s).1.1.projRange)).symm
      have hΨA : Ψ A = projISupS (fun i ↦ (ϕ (EA i)).1) :=
        (congrArg Ψ hA).trans (hΨ_projISup EA)
      have hΨB : Ψ B = projISupS (fun j ↦ (ϕ (EB j)).1) :=
        (congrArg Ψ hB).trans (hΨ_projISup EB)
      rw [hAB, hΨ_projISup E, hΨA, hΨB,
        starProj_ext_projRange, val_projJoinS, ContinuousLinearMap.projRange_projJoin,
        val_projISupS, ContinuousLinearMap.projRange_projISup, val_projISupS,
        ContinuousLinearMap.projRange_projISup, val_projISupS,
        ContinuousLinearMap.projRange_projISup]
      exact (Equiv.iSup_comp ec.symm (g := fun s ↦ (ϕ (Sum.elim EA EB s)).1.1.projRange)).trans
        (iSup_sum (f := fun s ↦ (ϕ (Sum.elim EA EB s)).1.1.projRange))
    have hΨ_one : Ψ 1 = 1 :=
      (projRank_eq_finrank_iff_starProj (Ψ 1)).mp
        ((hΨ_rank 1).trans (by rw [val_one_starProj, ContinuousLinearMap.projRank_one]))
    have hΨ_shrinking2 : IsJointSpectrumShrinking 2 Ψ := by
      rw [isJointSpectrumShrinking_two_iff]
      intro A B
      by_cases hnt : Nontrivial H
      · have h1_imp : ∀ R : StarProj H, R.1 = 1 → (Ψ R).1 = 1 := fun R hR1 ↦ by
          have hR : R = 1 := starProj_ext hR1
          rw [hR, hΨ_one, val_one_starProj]
        have hjoin_imp : ContinuousLinearMap.projJoin A.1 B.1 = 1 →
            ContinuousLinearMap.projJoin (Ψ A).1 (Ψ B).1 = 1 := fun hj ↦ by
          have hjS : projJoinS A B = 1 := starProj_ext hj
          have hΨj := congrArg Subtype.val (hΨ_join A B)
          rw [hjS, hΨ_one, val_one_starProj, val_projJoinS] at hΨj
          exact hΨj.symm
        have hmeet_imp : ContinuousLinearMap.projJoin A.1 B.1 = 1 →
            ContinuousLinearMap.projMeet A.1 B.1 = 0 →
            ContinuousLinearMap.projMeet (Ψ A).1 (Ψ B).1 = 0 := fun hj hm ↦ by
          have hj' := hjoin_imp hj
          have hmod1 := projRank_projJoinS_add_projRank_projMeetS (Ψ A) (Ψ B)
          have hmod2 := projRank_projJoinS_add_projRank_projMeetS A B
          rw [val_projJoinS, val_projMeetS, hj', ContinuousLinearMap.projRank_one,
            hΨ_rank A, hΨ_rank B] at hmod1
          rw [val_projJoinS, val_projMeetS, hj, hm, ContinuousLinearMap.projRank_one,
            ContinuousLinearMap.projRank_zero, add_zero] at hmod2
          rw [← ContinuousLinearMap.projRank_eq_zero_iff]
          omega
        intro c hc
        rw [(Ψ A).2.jointSpectrum_pair_eq (Ψ B).2 c] at hc
        rw [A.2.jointSpectrum_pair_eq B.2 c]
        rcases hc with hj' | ⟨hc0, hc1⟩ | ⟨hc1, hc0⟩ | ⟨hsum0, hm'⟩
        · exact Or.inl fun hj ↦ hj' (hjoin_imp hj)
        · refine Or.inr (Or.inl ⟨hc0, ?_⟩)
          rcases hc1 with h0 | hB1
          · exact Or.inl h0
          · exact Or.inr fun hB ↦ hB1 (h1_imp B hB)
        · refine Or.inr (Or.inr (Or.inl ⟨hc1, ?_⟩))
          rcases hc0 with h0 | hA1
          · exact Or.inl h0
          · exact Or.inr fun hA ↦ hA1 (h1_imp A hA)
        · by_cases hj : ContinuousLinearMap.projJoin A.1 B.1 = 1
          · exact Or.inr (Or.inr (Or.inr ⟨hsum0, fun hm ↦ hm' (hmeet_imp hj hm)⟩))
          · exact Or.inl hj
      · have hsub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
        have : Subsingleton (H →L[ℂ] H) := ⟨fun S T ↦ by ext x; exact Subsingleton.elim _ _⟩
        intro c hc
        rw [Algebra.mem_jointSpectrum_iff] at hc
        exact False.elim
          (hc ⟨⟨1, 1, mul_one 1, mul_one 1⟩, Subsingleton.elim _ _⟩)
    obtain ⟨α, β, f, hΨ_eq⟩ :=
      exists_semilinear_basis_data_of_isJointSpectrumShrinking hn hΨ_surj hΨ_shrinking2
    have hϕ_eq : ϕ = inducedRankOneProjMap α β f := funext fun P ↦ grassmannProj_ext <| by
      have h := congrArg Subtype.val ((hΨ_rankOne P).symm.trans (hΨ_eq P.1))
      simpa only [val_inducedRankOneProjMap] using h
    have horth_ind : ∀ P Q : GrassmannProj H 1, P.1.1 * Q.1.1 = 0 →
        (inducedRankOneProjMap α β f P).1.1 * (inducedRankOneProjMap α β f Q).1.1 = 0 := by
      intro P Q hPQ
      rw [← hϕ_eq]
      exact preserves_orthogonality_of_isJointSpectrumShrinkingRankOne_succ hn hsurj hφ_succ hPQ
    rcases unitary_or_antiunitary_of_inducedRankOneProjMap_preserves_orth (by omega) horth_ind with
      ⟨U, hU⟩ | ⟨U, hU⟩
    · refine Or.inl ⟨U, fun P ↦ ?_⟩
      rw [hϕ_eq, val_inducedRankOneProjMap, hU, val_unitaryConjStarProj]
    · refine Or.inr ⟨U, fun P ↦ ?_⟩
      rw [hϕ_eq, val_inducedRankOneProjMap, hU, val_antiunitaryConjStarProj]
  tfae_finish

/-- Bundled `GrassmannProj H 1`-valued version of `\label{thm 4.14}`
(`tfae_rankOne_more_of_surjective_finrank_ge_three`). -/
theorem tfae_rankOne_more_starProj_of_surjective_finrank_ge_three (hn : 3 ≤ Module.finrank ℂ H)
    {ϕ : GrassmannProj H 1 → GrassmannProj H 1} (hsurj : Function.Surjective ϕ) :
    [ ∃ k₀ ≥ Module.finrank ℂ H + 1, IsJointSpectrumShrinkingRankOne k₀ ϕ,
      ∃ k₀ ≥ Module.finrank ℂ H + 1, IsJointSpectrumPreservingRankOne k₀ ϕ,
      ∀ k ≥ Module.finrank ℂ H + 1, IsJointSpectrumShrinkingRankOne k ϕ,
      ∀ k ≥ Module.finrank ℂ H + 1, IsJointSpectrumPreservingRankOne k ϕ,
      (∃ U : H ≃ₗᵢ[ℂ] H, ϕ = unitaryConjGrassmannProj U) ∨
        (∃ U : H ≃ₗᵢ⋆[ℂ] H, ϕ = antiunitaryConjGrassmannProj U) ].TFAE := by
  have : FiniteDimensional ℂ H := Module.finite_of_finrank_pos (by omega)
  tfae_have 5 → 4 := by
    rintro (⟨U, rfl⟩ | ⟨U, rfl⟩) k _ P
    · exact isJointSpectrumPreservingRankOne_unitaryConjGrassmannProj k U P
    · exact isJointSpectrumPreservingRankOne_antiunitaryConjGrassmannProj k U P
  tfae_have 4 → 3 := fun h4 k hk ↦ (h4 k hk).isJointSpectrumShrinkingRankOne
  tfae_have 3 → 1 := fun h3 ↦ ⟨Module.finrank ℂ H + 1, le_rfl, h3 (Module.finrank ℂ H + 1) le_rfl⟩
  tfae_have 4 → 2 := fun h4 ↦ ⟨Module.finrank ℂ H + 1, le_rfl, h4 (Module.finrank ℂ H + 1) le_rfl⟩
  tfae_have 2 → 1 := by rintro ⟨k₀, hk₀, h2⟩; exact ⟨k₀, hk₀, h2.isJointSpectrumShrinkingRankOne⟩
  tfae_have 1 → 5 := by
    intro h1
    have h15 : (∃ k₀ ≥ Module.finrank ℂ H + 1, IsJointSpectrumShrinkingRankOne k₀ ϕ) ↔
        (∃ U : H ≃ₗᵢ[ℂ] H,
          ∀ P : GrassmannProj H 1, (ϕ P).1.1 = ContinuousLinearMap.unitaryStarConj U P.1.1) ∨
        (∃ U : H ≃ₗᵢ⋆[ℂ] H,
          ∀ P : GrassmannProj H 1,
            (ϕ P).1.1 = ContinuousLinearMap.antiunitaryConj U P.1.1) :=
      (tfae_rankOne_more_of_surjective_finrank_ge_three hn hsurj (ϕ := ϕ)).out 1 5
    rcases h15.mp h1 with ⟨U, hU⟩ | ⟨U, hU⟩
    · exact Or.inl ⟨U, funext fun P ↦ grassmannProj_ext (hU P)⟩
    · exact Or.inr ⟨U, funext fun P ↦ grassmannProj_ext (hU P)⟩
  tfae_finish

end RankOneSuccRigidity

/-! ### Part 4: Sharpness and non-vacuity witnesses on `EuclideanSpace ℂ (Fin 3)` -/

section RemarkSharpness

private noncomputable def witnessONB : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
  EuclideanSpace.basisFun (Fin 3) ℂ

private noncomputable def witnessNonOrthVec : Fin 3 → EuclideanSpace ℂ (Fin 3)
  | 0 => witnessONB 0
  | 1 => witnessONB 0 + witnessONB 1
  | 2 => witnessONB 2

private lemma witnessNonOrthVec_linearIndependent :
    LinearIndependent ℂ witnessNonOrthVec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : g 0 + g 1 = 0 := by
    have := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x.ofLp 0) hg
    rw [Fin.sum_univ_three] at this
    simpa [witnessNonOrthVec, witnessONB, EuclideanSpace.basisFun_apply] using this
  have h1 : g 1 = 0 := by
    have := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x.ofLp 1) hg
    rw [Fin.sum_univ_three] at this
    simpa [witnessNonOrthVec, witnessONB, EuclideanSpace.basisFun_apply] using this
  have h2 : g 2 = 0 := by
    have := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x.ofLp 2) hg
    rw [Fin.sum_univ_three] at this
    simpa [witnessNonOrthVec, witnessONB, EuclideanSpace.basisFun_apply] using this
  intro i; fin_cases i
  · change g 0 = 0; linear_combination h0 - h1
  · exact h1
  · exact h2

private noncomputable def witnessNonOrthBasis : Module.Basis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
  Module.Basis.mk witnessNonOrthVec_linearIndependent <| by
    rw [top_le_iff, eq_top_iff, ← witnessONB.toBasis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · have hsub : witnessNonOrthVec 1 - witnessNonOrthVec 0 = witnessONB 1 := by
        simp [witnessNonOrthVec]
      change witnessONB 1 ∈ Submodule.span ℂ (Set.range witnessNonOrthVec)
      rw [← hsub]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨1, rfl⟩) (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.subset_span ⟨2, rfl⟩

/-- Sharpness counterexample (final unnumbered Remark of Section 4.2, lines 813–818): on
`H = EuclideanSpace ℂ (Fin 3)` (`n = 3`), there exists a surjective map
`ϕ : GrassmannProj H 1 → GrassmannProj H 1` that preserves (hence shrinks) the joint spectrum of
every `3` rank-one projections, yet fails to preserve orthogonality and is not implemented by any
unitary or antiunitary conjugation. -/
theorem remark_rankOne_nTuple_not_orthogonal :
    ∃ ϕ : GrassmannProj (EuclideanSpace ℂ (Fin 3)) 1 →
        GrassmannProj (EuclideanSpace ℂ (Fin 3)) 1,
      Function.Surjective ϕ ∧
      IsJointSpectrumPreservingRankOne (Module.finrank ℂ (EuclideanSpace ℂ (Fin 3))) ϕ ∧
      IsJointSpectrumShrinkingRankOne (Module.finrank ℂ (EuclideanSpace ℂ (Fin 3))) ϕ ∧
      (∃ P Q : GrassmannProj (EuclideanSpace ℂ (Fin 3)) 1,
        P.1.1 * Q.1.1 = 0 ∧ (ϕ P).1.1 * (ϕ Q).1.1 ≠ 0) ∧
      ¬ ((∃ U : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3),
            ∀ P : GrassmannProj (EuclideanSpace ℂ (Fin 3)) 1,
              (ϕ P).1.1 = ContinuousLinearMap.unitaryStarConj U P.1.1) ∨
          (∃ U : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 3),
            ∀ P : GrassmannProj (EuclideanSpace ℂ (Fin 3)) 1,
              (ϕ P).1.1 = ContinuousLinearMap.antiunitaryConj U P.1.1)) := by
  let H := EuclideanSpace ℂ (Fin 3)
  have hdim : Module.finrank ℂ H = 3 := finrank_euclideanSpace_fin
  let e : Fin (Module.finrank ℂ H) ≃ Fin 3 := finCongr hdim
  let α : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H := witnessONB.reindex e.symm
  let β : Module.Basis (Fin (Module.finrank ℂ H)) ℂ H := witnessNonOrthBasis.reindex e.symm
  let ϕ : GrassmannProj H 1 → GrassmannProj H 1 :=
    inducedRankOneProjMap α β (RingEquiv.refl ℂ)
  have htfae := tfae_inducedRankOneProjMap_of_surjective_finrank_ge_three (by omega)
    (inducedRankOneProjMap_bijective α β (RingEquiv.refl ℂ)).2 (ϕ := ϕ)
  have h21 : (∃ (α : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
        (β : Module.Basis (Fin (Module.finrank ℂ H)) ℂ H) (f : ℂ ≃+* ℂ),
        ∀ P : GrassmannProj H 1, ϕ P = inducedRankOneProjMap α β f P) ↔
      IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) ϕ := htfae.out 2 1
  have hpres : IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) ϕ :=
    h21.mp ⟨α, β, RingEquiv.refl ℂ, fun _ ↦ rfl⟩
  have hv0 : witnessONB 0 ≠ 0 := by simpa using witnessONB.toBasis.ne_zero 0
  have hv1 : witnessONB 1 ≠ 0 := by simpa using witnessONB.toBasis.ne_zero 1
  let P₀ : GrassmannProj H 1 := rankOneGrassmannProj (witnessONB 0) hv0
  let P₁ : GrassmannProj H 1 := rankOneGrassmannProj (witnessONB 1) hv1
  have horth : P₀.1.1 * P₁.1.1 = 0 := by
    dsimp only [P₀, P₁]
    rw [val_rankOneGrassmannProj, val_rankOneGrassmannProj, rankOneStarProj_mul_eq_zero_iff]
    exact witnessONB.inner_eq_zero (by decide)
  have hnot_orth : (ϕ P₀).1.1 * (ϕ P₁).1.1 ≠ 0 := by
    have h0 : (ϕ P₀).1 = rankOneStarProj (witnessNonOrthVec 0) := by
      have hα0 : witnessONB 0 = α (e.symm 0) := by simp [α]
      have hβ0 : β (e.symm 0) = witnessNonOrthVec 0 := by
        simp [β, witnessNonOrthBasis]
      dsimp only [P₀]
      rw [val_inducedRankOneProjMap, val_rankOneGrassmannProj, hα0,
        inducedProjMap_rankOneStarProj, semilinearBasisEquiv_apply_basis, hβ0]
    have h1 : (ϕ P₁).1 = rankOneStarProj (witnessNonOrthVec 1) := by
      have hα1 : witnessONB 1 = α (e.symm 1) := by simp [α]
      have hβ1 : β (e.symm 1) = witnessNonOrthVec 1 := by
        simp [β, witnessNonOrthBasis]
      dsimp only [P₁]
      rw [val_inducedRankOneProjMap, val_rankOneGrassmannProj, hα1,
        inducedProjMap_rankOneStarProj, semilinearBasisEquiv_apply_basis, hβ1]
    rw [congrArg Subtype.val h0, congrArg Subtype.val h1, ne_eq, rankOneStarProj_mul_eq_zero_iff]
    simp [witnessNonOrthVec, inner_add_right,
      witnessONB.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1)]
  refine ⟨ϕ, (inducedRankOneProjMap_bijective α β (RingEquiv.refl ℂ)).2, hpres,
    hpres.isJointSpectrumShrinkingRankOne, ⟨P₀, P₁, horth, hnot_orth⟩, ?_⟩
  rintro (⟨U, hU⟩ | ⟨U, hU⟩)
  · apply hnot_orth
    rw [hU P₀, hU P₁, ← ContinuousLinearMap.unitaryStarConj_mul, horth,
      ContinuousLinearMap.unitaryStarConj_zero]
  · apply hnot_orth
    rw [hU P₀, hU P₁, ← ContinuousLinearMap.antiunitaryConj_mul, horth,
      ContinuousLinearMap.antiunitaryConj_zero]

/-- Joint-hypothesis non-vacuity witness for Theorems 1.1–1.4 on `EuclideanSpace ℂ (Fin 3)`:
there exist a non-identity surjective map `φ` on `StarProj (EuclideanSpace ℂ (Fin 3))` preserving
all `k`-tuple joint spectra (implemented by antiunitary conjugation) and a non-identity surjective
map `ϕ` on `GrassmannProj (EuclideanSpace ℂ (Fin 3)) 1` preserving all `k`-tuple rank-one joint
spectra. -/
theorem exists_nontrivial_jointSpectrum_maps_fin_three :
    3 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) ∧
    (∃ φ : StarProj (EuclideanSpace ℂ (Fin 3)) → StarProj (EuclideanSpace ℂ (Fin 3)),
      Function.Surjective φ ∧ φ ≠ id ∧ ∀ k ≥ 2, IsJointSpectrumPreserving k φ) ∧
    (∃ ϕ : GrassmannProj (EuclideanSpace ℂ (Fin 3)) 1 →
        GrassmannProj (EuclideanSpace ℂ (Fin 3)) 1,
      Function.Surjective ϕ ∧ ϕ ≠ id ∧ ∀ k ≥ 1, IsJointSpectrumPreservingRankOne k ϕ) := by
  let H := EuclideanSpace ℂ (Fin 3)
  have hdim : Module.finrank ℂ H = 3 := finrank_euclideanSpace_fin
  let U : H ≃ₗᵢ⋆[ℂ] H := basisAntiunitaryEquiv witnessONB witnessONB
  let φ : StarProj H → StarProj H := antiunitaryConjStarProj U
  let ϕ : GrassmannProj H 1 → GrassmannProj H 1 := antiunitaryConjGrassmannProj U
  have hφ_surj : Function.Surjective φ := fun P ↦ ⟨antiunitaryConjStarProj U.symm P,
    starProj_ext (ContinuousLinearMap.antiunitaryConj_antiunitaryConj_symm U P.1)⟩
  have hϕ_surj : Function.Surjective ϕ := fun P ↦ ⟨antiunitaryConjGrassmannProj U.symm P,
    grassmannProj_ext (ContinuousLinearMap.antiunitaryConj_antiunitaryConj_symm U P.1.1)⟩
  let v : H := witnessONB 0 + Complex.I • witnessONB 1
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrArg (fun x : H ↦ x.ofLp 0) h0
    simp [v, witnessONB, EuclideanSpace.basisFun_apply] at this
  have hv_not_fixed : φ (rankOneStarProj v) ≠ rankOneStarProj v := by
    intro hP
    have h1 : φ (rankOneStarProj v) =
        rankOneStarProj (witnessONB 0 - Complex.I • witnessONB 1) := by
      have hconj : inducedProjMap witnessONB witnessONB.toBasis complexConjRingEquiv = φ :=
        inducedProjMap_eq_antiunitaryConjStarProj witnessONB witnessONB (fun _ ↦ rfl)
      rw [← hconj, inducedProjMap_rankOneStarProj]
      congr 1
      have hsum : v = ∑ i : Fin 3, (![(1 : ℂ), Complex.I, 0] i) • witnessONB i := by
        rw [Fin.sum_univ_three]; simp [v]
      rw [hsum, semilinearBasisEquiv_sum, Fin.sum_univ_three]
      simp [sub_eq_add_neg]
    rw [h1] at hP
    have hmem : witnessONB 0 - Complex.I • witnessONB 1 ∈ (rankOneStarProj v).1.projRange := by
      rw [← hP, val_rankOneStarProj, ContinuousLinearMap.projRange_spanSingletonProj]
      exact Submodule.mem_span_singleton_self _
    rw [val_rankOneStarProj, ContinuousLinearMap.projRange_spanSingletonProj,
      Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc0 : c = 1 := by
      have := congrArg (fun x : H ↦ x.ofLp 0) hc
      simpa [v, witnessONB, EuclideanSpace.basisFun_apply] using this
    have hc1 : c * Complex.I = -Complex.I := by
      have := congrArg (fun x : H ↦ x.ofLp 1) hc
      simpa [v, witnessONB, EuclideanSpace.basisFun_apply] using this
    rw [hc0, one_mul] at hc1
    have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination hc1
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero h2I
  have hφ_ne : φ ≠ id := fun hEq ↦ hv_not_fixed (congrFun hEq (rankOneStarProj v))
  have hϕ_ne : ϕ ≠ id := fun hEq ↦
    hv_not_fixed (congrArg Subtype.val (congrFun hEq (rankOneGrassmannProj v hv_ne)))
  exact ⟨hdim.ge,
    ⟨φ, hφ_surj, hφ_ne, fun k _ ↦ isJointSpectrumPreserving_antiunitaryConjStarProj k U⟩,
    ⟨ϕ, hϕ_surj, hϕ_ne,
      fun k _ ↦ isJointSpectrumPreservingRankOne_antiunitaryConjGrassmannProj k U⟩⟩

end RemarkSharpness

end Papers.arxiv_2212_12895
