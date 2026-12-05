module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wenhua Qian, Dandan Xiao, Tanghong Tao, Wenming Wu, and Xin Yi, "Joint spectrum shrinking maps
on projections", arXiv:2212.12895 (arXiv:2212.12895v1), https://arxiv.org/abs/2212.12895.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2212_12895.Defs

/-!
# Lattice Isomorphism and Pairwise Joint-Spectrum Preservation

Any surjective map `φ : StarProj H → StarProj H` on the orthogonal projections of a
finite-dimensional complex Hilbert space `H` that shrinks the joint spectrum of every pair of
orthogonal projections fixes `0` and `1`, preserves projection rank, restricts to a bijection on
each Grassmann space, is globally bijective with lattice-isomorphic inverse and forward action, and
consequently preserves the joint spectrum of every pair of orthogonal projections.

## Main declarations

* `Papers.arxiv_2212_12895.map_one_of_isJointSpectrumShrinking`,
  `Papers.arxiv_2212_12895.map_zero_of_isJointSpectrumShrinking`: `φ 1 = 1` and `φ 0 = 0`.
* `Papers.arxiv_2212_12895.projJoinS_map_eq_one_of_isJointSpectrumShrinking`,
  `Papers.arxiv_2212_12895.projJoinS_and_projMeetS_map_of_isJointSpectrumShrinking`: preservation
  of spanning joins `P ∨ Q = 1` and complementary pairs `P ∨ Q = 1, P ∧ Q = 0`.
* `Papers.arxiv_2212_12895.projRank_map_eq_of_projRank_eq`,
  `Papers.arxiv_2212_12895.projRank_map_eq_of_isJointSpectrumShrinking`,
  `Papers.arxiv_2212_12895.image_projRank_eq_of_isJointSpectrumShrinking`: invariance of
  projection rank and of every Grassmann stratum `𝒫_k(H)`.
* `Papers.arxiv_2212_12895.le_of_map_le_of_projRank_eq_finrank_sub_one`,
  `Papers.arxiv_2212_12895.codimOneMap`,
  `Papers.arxiv_2212_12895.codimOneMap_bijective`,
  `Papers.arxiv_2212_12895.bijOn_codimOne_of_isJointSpectrumShrinking`,
  `Papers.arxiv_2212_12895.codimOneEquiv`: order reflection against codimension-one projections
  and bijectivity of `φ` on `𝒫_{n-1}(H)`.
* `Papers.arxiv_2212_12895.eq_projIInfS_codimOneEquiv_symm`,
  `Papers.arxiv_2212_12895.bijective_of_isJointSpectrumShrinking`,
  `Papers.arxiv_2212_12895.shrinkingEquiv`: determination of preimages by codimension-one
  infimum decompositions and global bijectivity of `φ`.
* `Papers.arxiv_2212_12895.shrinkingEquiv_symm_eq_projIInfS_of_codimOne`,
  `Papers.arxiv_2212_12895.shrinkingEquiv_symm_mono`,
  `Papers.arxiv_2212_12895.shrinkingEquiv_symm_projMeetS`,
  `Papers.arxiv_2212_12895.shrinkingEquiv_symm_projJoinS`,
  `Papers.arxiv_2212_12895.map_projMeetS_of_isJointSpectrumShrinking`,
  `Papers.arxiv_2212_12895.map_projJoinS_of_isJointSpectrumShrinking`,
  `Papers.arxiv_2212_12895.map_le_map_iff_of_isJointSpectrumShrinking`,
  `Papers.arxiv_2212_12895.map_projISupS_of_isJointSpectrumShrinking`,
  `Papers.arxiv_2212_12895.map_projIInfS_of_isJointSpectrumShrinking`: lattice-isomorphism
  identities for `φ⁻¹` and `φ`.
* `Papers.arxiv_2212_12895.isJointSpectrumPreserving_two_of_isJointSpectrumShrinking`: every
  surjective map shrinking pairwise joint spectra preserves pairwise joint spectra.

## Source correspondence

* `Papers.arxiv_2212_12895.map_one_of_isJointSpectrumShrinking`,
  `Papers.arxiv_2212_12895.map_zero_of_isJointSpectrumShrinking`: `\label{lem 2.1}` of
  `main.tex` (`arXiv:2212.12895v1`).
* `Papers.arxiv_2212_12895.projJoinS_map_eq_one_of_isJointSpectrumShrinking`: `\label{lem 2.2}`.
* `Papers.arxiv_2212_12895.projJoinS_and_projMeetS_map_of_isJointSpectrumShrinking`:
  `\label{lem 2.3}`.
* `Papers.arxiv_2212_12895.projRank_map_eq_of_projRank_eq`,
  `Papers.arxiv_2212_12895.projRank_map_eq_of_isJointSpectrumShrinking`,
  `Papers.arxiv_2212_12895.image_projRank_eq_of_isJointSpectrumShrinking`: `\label{lem 2.4}`.
* `Papers.arxiv_2212_12895.le_of_map_le_of_projRank_eq_finrank_sub_one`,
  `Papers.arxiv_2212_12895.codimOneMap_bijective`,
  `Papers.arxiv_2212_12895.bijOn_codimOne_of_isJointSpectrumShrinking`,
  `Papers.arxiv_2212_12895.codimOneEquiv`: `\label{lem 2.5}`.
* `Papers.arxiv_2212_12895.eq_projIInfS_codimOneEquiv_symm`,
  `Papers.arxiv_2212_12895.bijective_of_isJointSpectrumShrinking`: `\label{prop 2.7}`.
* `Papers.arxiv_2212_12895.shrinkingEquiv_symm_eq_projIInfS_of_codimOne`,
  `Papers.arxiv_2212_12895.shrinkingEquiv_symm_mono`,
  `Papers.arxiv_2212_12895.shrinkingEquiv_symm_projMeetS`,
  `Papers.arxiv_2212_12895.shrinkingEquiv_symm_projJoinS`: `\label{cor 2.8}`.
* `Papers.arxiv_2212_12895.isJointSpectrumPreserving_two_of_isJointSpectrumShrinking`:
  `\label{thm 2.9}`.
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace Papers.arxiv_2212_12895

section BasicShrinking

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

/-! ### Part 1: Fixed endpoints and complementary pairs -/

/-- A map on `StarProj H` that shrinks the joint spectrum of pairs maps `1` to `1`. -/
theorem map_one_of_isJointSpectrumShrinking {φ : StarProj H → StarProj H}
    (hφ : IsJointSpectrumShrinking 2 φ) : φ 1 = 1 := by
  have hpair := (isJointSpectrumShrinking_two_iff φ).mp hφ 1 1
  have hnot : ![(1 : ℂ), 0] ∉ Algebra.jointSpectrum ℂ ![(1 : H →L[ℂ] H), 1] := by
    rw [Algebra.mem_jointSpectrum_iff, Fin.sum_univ_two]; simp
  have hnot' : ![(1 : ℂ), 0] ∉ Algebra.jointSpectrum ℂ ![(φ 1).1, (φ 1).1] :=
    fun h ↦ hnot (hpair h)
  rw [Algebra.mem_jointSpectrum_iff, Fin.sum_univ_two, not_not] at hnot'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul,
    zero_smul, add_zero] at hnot'
  exact starProj_ext ((φ 1).2.isUnit_iff_eq_one.mp hnot')

/-- A map on `StarProj H` that shrinks the joint spectrum of pairs maps `0` to `0`. -/
theorem map_zero_of_isJointSpectrumShrinking {φ : StarProj H → StarProj H}
    (hφ : IsJointSpectrumShrinking 2 φ) : φ 0 = 0 := by
  have h1 : φ 1 = 1 := map_one_of_isJointSpectrumShrinking hφ
  have hpair := (isJointSpectrumShrinking_two_iff φ).mp hφ 1 0
  have hnot : ![(1 : ℂ), -1] ∉ Algebra.jointSpectrum ℂ ![(1 : H →L[ℂ] H), 0] := by
    rw [Algebra.mem_jointSpectrum_iff, Fin.sum_univ_two]; simp
  have hnot' : ![(1 : ℂ), -1] ∉ Algebra.jointSpectrum ℂ ![(φ 1).1, (φ 0).1] :=
    fun h ↦ hnot (hpair h)
  rw [h1, val_one_starProj, Algebra.mem_jointSpectrum_iff, Fin.sum_univ_two, not_not] at hnot'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul,
    neg_smul, ← sub_eq_add_neg] at hnot'
  exact starProj_ext (sub_eq_self.mp ((φ 0).2.one_sub.isUnit_iff_eq_one.mp hnot'))

/-- If `projJoinS P Q = 1` and `φ` shrinks pairwise joint spectra, then
`projJoinS (φ P) (φ Q) = 1`. -/
theorem projJoinS_map_eq_one_of_isJointSpectrumShrinking {φ : StarProj H → StarProj H}
    (hφ : IsJointSpectrumShrinking 2 φ) {P Q : StarProj H} (hjoin : projJoinS P Q = 1) :
    projJoinS (φ P) (φ Q) = 1 := by
  have hpair := (isJointSpectrumShrinking_two_iff φ).mp hφ P Q
  have hunit : IsUnit (P.1 + Q.1) :=
    (P.2.isUnit_add_iff_projJoin_eq_one Q.2).mpr (congrArg Subtype.val hjoin)
  have hnot : ![(1 : ℂ), 1] ∉ Algebra.jointSpectrum ℂ ![P.1, Q.1] := by
    rw [Algebra.mem_jointSpectrum_iff, Fin.sum_univ_two]; simpa using hunit
  have hnot' : ![(1 : ℂ), 1] ∉ Algebra.jointSpectrum ℂ ![(φ P).1, (φ Q).1] :=
    fun h ↦ hnot (hpair h)
  rw [Algebra.mem_jointSpectrum_iff, Fin.sum_univ_two, not_not] at hnot'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul] at hnot'
  exact starProj_ext (((φ P).2.isUnit_add_iff_projJoin_eq_one (φ Q).2).mp hnot')

/-- If `projJoinS P Q = 1` and `projMeetS P Q = 0`, any map `φ` shrinking pairwise joint spectra
satisfies `projJoinS (φ P) (φ Q) = 1` and `projMeetS (φ P) (φ Q) = 0`. -/
theorem projJoinS_and_projMeetS_map_of_isJointSpectrumShrinking {φ : StarProj H → StarProj H}
    (hφ : IsJointSpectrumShrinking 2 φ) {P Q : StarProj H}
    (hjoin : projJoinS P Q = 1) (hmeet : projMeetS P Q = 0) :
    projJoinS (φ P) (φ Q) = 1 ∧ projMeetS (φ P) (φ Q) = 0 := by
  have hpair := (isJointSpectrumShrinking_two_iff φ).mp hφ P Q
  have hunit : IsUnit (P.1 - Q.1) :=
    (P.2.isUnit_sub_iff_projJoin_eq_one_and_projMeet_eq_zero Q.2).mpr
      ⟨congrArg Subtype.val hjoin, congrArg Subtype.val hmeet⟩
  have hnot : ![(1 : ℂ), -1] ∉ Algebra.jointSpectrum ℂ ![P.1, Q.1] := by
    rw [Algebra.mem_jointSpectrum_iff, Fin.sum_univ_two]; simpa [sub_eq_add_neg] using hunit
  have hnot' : ![(1 : ℂ), -1] ∉ Algebra.jointSpectrum ℂ ![(φ P).1, (φ Q).1] :=
    fun h ↦ hnot (hpair h)
  rw [Algebra.mem_jointSpectrum_iff, Fin.sum_univ_two, not_not] at hnot'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul,
    neg_smul, ← sub_eq_add_neg] at hnot'
  obtain ⟨hj, hm⟩ :=
    ((φ P).2.isUnit_sub_iff_projJoin_eq_one_and_projMeet_eq_zero (φ Q).2).mp hnot'
  exact ⟨starProj_ext hj, starProj_ext hm⟩

/-! ### Part 2: Invariance of projection rank and Grassmann spaces -/

private lemma projRank_starProjOfSubmodule (U : Submodule ℂ H) :
    (starProjOfSubmodule U).1.projRank = Module.finrank ℂ U := by
  have h : (starProjOfSubmodule U).1.projRange = U := by
    rw [val_starProjOfSubmodule, ContinuousLinearMap.projRange_starProjection]
  rw [ContinuousLinearMap.projRank_def, h]

private lemma projRank_lt_finrank_of_ne_one {P : StarProj H} (hP : P ≠ 1) :
    P.1.projRank < Module.finrank ℂ H :=
  lt_of_le_of_ne (ContinuousLinearMap.projRank_le_finrank P.1)
    fun h ↦ hP ((projRank_eq_finrank_iff_starProj P).mp h)

omit [CompleteSpace H] in
private lemma finrank_lt_of_lt {s t : Submodule ℂ H} (hlt : s < t) :
    Module.finrank ℂ s < Module.finrank ℂ t :=
  lt_of_le_of_ne (Submodule.finrank_mono hlt.le)
    fun hEq ↦ hlt.ne (Submodule.eq_of_le_of_finrank_eq hlt.le hEq)

omit [CompleteSpace H] in
private lemma sup_span_singleton_eq_of_mem_notMem {M U : Submodule ℂ H} (hMU : M ≤ U)
    (hdim : Module.finrank ℂ M + 1 = Module.finrank ℂ U) {v : H} (hvU : v ∈ U) (hvM : v ∉ M) :
    M ⊔ (ℂ ∙ v) = U := by
  have hle : M ⊔ (ℂ ∙ v) ≤ U := sup_le hMU ((Submodule.span_singleton_le_iff_mem v U).mpr hvU)
  have hlt : M < M ⊔ (ℂ ∙ v) := lt_of_le_not_ge le_sup_left fun h ↦
    hvM (h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
  have hgt := finrank_lt_of_lt hlt
  have hle_dim := Submodule.finrank_mono hle
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

private lemma projRank_map_eq_of_adjacent {φ : StarProj H → StarProj H}
    (hφ : IsJointSpectrumShrinking 2 φ) {P Q : StarProj H} {k : ℕ}
    (hP : P.1.projRank = k) (hQ : Q.1.projRank = k)
    (hmeet : (projMeetS P Q).1.projRank + 1 = k) :
    (φ P).1.projRank = (φ Q).1.projRank := by
  set M : Submodule ℂ H := P.1.projRange ⊓ Q.1.projRange with hM_def
  have hM_dim : Module.finrank ℂ M + 1 = k := by
    rwa [ContinuousLinearMap.projRank_def, val_projMeetS,
      ContinuousLinearMap.projRange_projMeet, ← hM_def] at hmeet
  have hMP_lt : M < P.1.projRange := lt_of_le_of_ne inf_le_left fun hEq ↦ by
    have hd : Module.finrank ℂ M = k := by rw [hEq, ← ContinuousLinearMap.projRank_def, hP]
    omega
  have hMQ_lt : M < Q.1.projRange := lt_of_le_of_ne inf_le_right fun hEq ↦ by
    have hd : Module.finrank ℂ M = k := by rw [hEq, ← ContinuousLinearMap.projRank_def, hQ]
    omega
  obtain ⟨α, hαP, hαM⟩ := IsConcreteLE.exists_of_lt hMP_lt
  obtain ⟨β, hβQ, hβM⟩ := IsConcreteLE.exists_of_lt hMQ_lt
  have hP_eq : M ⊔ (ℂ ∙ α) = P.1.projRange :=
    sup_span_singleton_eq_of_mem_notMem inf_le_left
      (hM_dim.trans (hP.symm.trans (ContinuousLinearMap.projRank_def P.1))) hαP hαM
  have hQ_eq : M ⊔ (ℂ ∙ β) = Q.1.projRange :=
    sup_span_singleton_eq_of_mem_notMem inf_le_right
      (hM_dim.trans (hQ.symm.trans (ContinuousLinearMap.projRank_def Q.1))) hβQ hβM
  set W : Submodule ℂ H := P.1.projRange ⊔ Q.1.projRange with hW_def
  have hW_dim : Module.finrank ℂ W = k + 1 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq P.1.projRange Q.1.projRange
    rw [← hW_def, ← hM_def, ← ContinuousLinearMap.projRank_def,
      ← ContinuousLinearMap.projRank_def, hP, hQ] at hmod
    omega
  have hαβ_ne : α + β ≠ 0 := fun h0 ↦
    hαM ⟨hαP, (eq_neg_of_add_eq_zero_left h0) ▸ Q.1.projRange.neg_mem hβQ⟩
  set U : Submodule ℂ H := (ℂ ∙ (α + β)) ⊔ Wᗮ with hU_def
  have hαβ_W : α + β ∈ W :=
    Submodule.add_mem _ (Submodule.mem_sup_left hαP) (Submodule.mem_sup_right hβQ)
  have hU_inf : (ℂ ∙ (α + β)) ⊓ Wᗮ = ⊥ := eq_bot_iff.mpr <| by
    have hsub : (ℂ ∙ (α + β)) ⊓ Wᗮ ≤ W ⊓ Wᗮ :=
      inf_le_inf_right _ ((Submodule.span_singleton_le_iff_mem _ W).mpr hαβ_W)
    rwa [Submodule.inf_orthogonal_eq_bot] at hsub
  have hU_dim : k + Module.finrank ℂ U = Module.finrank ℂ H := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ (α + β)) Wᗮ
    rw [← hU_def, hU_inf, finrank_bot, add_zero, finrank_span_singleton hαβ_ne] at h1
    have h2 := W.finrank_add_finrank_orthogonal
    omega
  have hPU_sup : P.1.projRange ⊔ U = ⊤ := by
    rw [eq_top_iff, ← W.sup_orthogonal_of_hasOrthogonalProjection]
    refine sup_le ?_ (le_trans le_sup_right le_sup_right)
    rw [hW_def]; refine sup_le le_sup_left ?_; rw [← hQ_eq]
    refine sup_le (le_trans inf_le_left le_sup_left)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    have hsum : α + β ∈ P.1.projRange ⊔ U :=
      Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    simpa using Submodule.sub_mem _ hsum (Submodule.mem_sup_left hαP)
  have hQU_sup : Q.1.projRange ⊔ U = ⊤ := by
    rw [eq_top_iff, ← W.sup_orthogonal_of_hasOrthogonalProjection]
    refine sup_le ?_ (le_trans le_sup_right le_sup_right)
    rw [hW_def]; refine sup_le ?_ le_sup_left; rw [← hP_eq]
    refine sup_le (le_trans inf_le_right le_sup_left)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    have hsum : α + β ∈ Q.1.projRange ⊔ U :=
      Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    simpa using Submodule.sub_mem _ hsum (Submodule.mem_sup_left hβQ)
  have hPU_inf : P.1.projRange ⊓ U = ⊥ := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq P.1.projRange U
    rw [hPU_sup, finrank_top, ← ContinuousLinearMap.projRank_def, hP, hU_dim] at hmod
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hQU_inf : Q.1.projRange ⊓ U = ⊥ := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq Q.1.projRange U
    rw [hQU_sup, finrank_top, ← ContinuousLinearMap.projRank_def, hQ, hU_dim] at hmod
    exact Submodule.finrank_eq_zero.mp (by omega)
  let R : StarProj H := starProjOfSubmodule U
  have hPR : projJoinS P R = 1 ∧ projMeetS P R = 0 := by
    rw [starProj_ext_projRange, starProj_ext_projRange]; simp [R, hPU_sup, hPU_inf]
  have hQR : projJoinS Q R = 1 ∧ projMeetS Q R = 0 := by
    rw [starProj_ext_projRange, starProj_ext_projRange]; simp [R, hQU_sup, hQU_inf]
  obtain ⟨hPR1, hPR0⟩ := projJoinS_and_projMeetS_map_of_isJointSpectrumShrinking hφ hPR.1 hPR.2
  obtain ⟨hQR1, hQR0⟩ := projJoinS_and_projMeetS_map_of_isJointSpectrumShrinking hφ hQR.1 hQR.2
  have hm1 := projRank_projJoinS_add_projRank_projMeetS (φ P) (φ R)
  have hm2 := projRank_projJoinS_add_projRank_projMeetS (φ Q) (φ R)
  rw [hPR1, hPR0, val_one_starProj, val_zero_starProj, ContinuousLinearMap.projRank_one,
    ContinuousLinearMap.projRank_zero, add_zero] at hm1
  rw [hQR1, hQR0, val_one_starProj, val_zero_starProj, ContinuousLinearMap.projRank_one,
    ContinuousLinearMap.projRank_zero, add_zero] at hm2
  omega

private lemma exists_hyperplane_containing {M U : Submodule ℂ H} (hMU : M < U) :
    ∃ N : Submodule ℂ H, M ≤ N ∧ N ≤ U ∧ Module.finrank ℂ N + 1 = Module.finrank ℂ U := by
  have hne_bot : U ⊓ Mᗮ ≠ ⊥ := fun hbot ↦ hMU.ne <| le_antisymm hMU.le fun x hxU ↦ by
    let pM := starProjOfSubmodule M
    have hpMx_mem : pM.1 x ∈ M := by
      rw [← ContinuousLinearMap.projRange_starProjection M]; exact ⟨x, rfl⟩
    have hdiff_orth : x - pM.1 x ∈ Mᗮ := by
      have h := pM.2.sub_mem_orthogonal_projRange x
      rwa [val_starProjOfSubmodule, ContinuousLinearMap.projRange_starProjection] at h
    have hm : x - pM.1 x ∈ U ⊓ Mᗮ := ⟨Submodule.sub_mem _ hxU (hMU.le hpMx_mem), hdiff_orth⟩
    rw [hbot, Submodule.mem_bot] at hm
    rwa [sub_eq_zero.mp hm]
  obtain ⟨v, ⟨hvU, hvM⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  set N : Submodule ℂ H := U ⊓ (ℂ ∙ v)ᗮ
  have hMN : M ≤ N := by
    refine le_inf hMU.le fun m hm ↦ ?_
    rw [Submodule.mem_orthogonal]; intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [inner_smul_left, Submodule.inner_left_of_mem_orthogonal hm hvM, mul_zero]
  have hsup : N ⊔ (ℂ ∙ v) = U := by
    refine le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem v U).mpr hvU)) ?_
    intro x hxU
    let pv := rankOneStarProj v
    have hpvx : pv.1 x ∈ ℂ ∙ v := by
      rw [← ContinuousLinearMap.projRange_spanSingletonProj v]; exact ⟨x, rfl⟩
    have hdiff_orth : x - pv.1 x ∈ (ℂ ∙ v)ᗮ := by
      have h := pv.2.sub_mem_orthogonal_projRange x
      rwa [val_rankOneStarProj, ContinuousLinearMap.projRange_spanSingletonProj] at h
    have hdiff_N : x - pv.1 x ∈ N :=
      ⟨Submodule.sub_mem _ hxU (((Submodule.span_singleton_le_iff_mem v U).mpr hvU) hpvx),
        hdiff_orth⟩
    rw [← sub_add_cancel x (pv.1 x)]; exact Submodule.add_mem_sup hdiff_N hpvx
  have hinf : N ⊓ (ℂ ∙ v) = ⊥ := le_bot_iff.mp ((inf_le_inf_right (ℂ ∙ v) inf_le_right).trans
    (by rw [inf_comm, Submodule.inf_orthogonal_eq_bot]))
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq N (ℂ ∙ v)
  rw [hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at hmod
  exact ⟨N, hMN, inf_le_left, hmod.symm⟩

/-- Any map `φ : StarProj H → StarProj H` shrinking pairwise joint spectra maps projections of
equal rank to projections of equal rank. -/
theorem projRank_map_eq_of_projRank_eq {φ : StarProj H → StarProj H}
    (hφ : IsJointSpectrumShrinking 2 φ) {P Q : StarProj H}
    (hrank : P.1.projRank = Q.1.projRank) :
    (φ P).1.projRank = (φ Q).1.projRank := by
  suffices ∀ d : ℕ, ∀ A B : StarProj H, A.1.projRank = B.1.projRank →
      A.1.projRank - (projMeetS A B).1.projRank ≤ d →
      (φ A).1.projRank = (φ B).1.projRank from
    this (P.1.projRank - (projMeetS P Q).1.projRank) P Q hrank le_rfl
  intro d; induction d with
  | zero =>
    intro A B hAB hd
    have hle_meet : projMeetS A B ≤ A := projMeetS_le_left A B
    have hrank_le : (projMeetS A B).1.projRank ≤ A.1.projRank :=
      Submodule.finrank_mono (starProj_le_iff_projRange_le.mp hle_meet)
    have hrank_eq : (projMeetS A B).1.projRank = A.1.projRank := by omega
    rw [← eq_of_le_of_projRank_eq hle_meet hrank_eq,
      eq_of_le_of_projRank_eq (projMeetS_le_right A B) (hrank_eq.trans hAB)]
  | succ d ih =>
    intro A B hAB hd
    by_cases hle_d : A.1.projRank - (projMeetS A B).1.projRank ≤ d
    · exact ih A B hAB hle_d
    · set M : Submodule ℂ H := A.1.projRange ⊓ B.1.projRange with hM_def
      have hM_rank : Module.finrank ℂ M = (projMeetS A B).1.projRank := by
        rw [ContinuousLinearMap.projRank_def, val_projMeetS,
          ContinuousLinearMap.projRange_projMeet, ← hM_def]
      have hMA_lt : M < A.1.projRange := lt_of_le_of_ne inf_le_left fun hEq ↦ by
        rw [hEq, ← ContinuousLinearMap.projRank_def] at hM_rank; omega
      have hMB_lt : M < B.1.projRange := lt_of_le_of_ne inf_le_right fun hEq ↦ by
        rw [hEq, ← ContinuousLinearMap.projRank_def, ← hAB] at hM_rank; omega
      obtain ⟨N, hMN, hNA, hN_dim⟩ := exists_hyperplane_containing hMA_lt
      obtain ⟨β, hβB, hβM⟩ := IsConcreteLE.exists_of_lt hMB_lt
      have hβ_notN : β ∉ N := fun hβN ↦ hβM ⟨hNA hβN, hβB⟩
      have hβ_ne : β ≠ 0 := fun h0 ↦ hβ_notN (h0 ▸ N.zero_mem)
      have hNβ_inf : N ⊓ (ℂ ∙ β) = ⊥ := by
        rw [Submodule.eq_bot_iff]; rintro x ⟨hxN, hxβ⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxβ
        by_cases hc : c = 0
        · simp [hc]
        · exact False.elim (hβ_notN ((inv_smul_smul₀ hc β) ▸ N.smul_mem c⁻¹ hxN))
      let A' : StarProj H := starProjOfSubmodule (N ⊔ (ℂ ∙ β))
      have hA'_range : A'.1.projRange = N ⊔ (ℂ ∙ β) := by
        rw [val_starProjOfSubmodule, ContinuousLinearMap.projRange_starProjection]
      have hA'_rank : A'.1.projRank = A.1.projRank := by
        rw [projRank_starProjOfSubmodule, ContinuousLinearMap.projRank_def]
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq N (ℂ ∙ β)
        rw [hNβ_inf, finrank_bot, add_zero, finrank_span_singleton hβ_ne] at hmod
        exact hmod.trans hN_dim
      have hAA'_adj : (projMeetS A A').1.projRank + 1 = A.1.projRank := by
        have hge : Module.finrank ℂ N ≤ (projMeetS A A').1.projRank := by
          rw [ContinuousLinearMap.projRank_def, val_projMeetS,
            ContinuousLinearMap.projRange_projMeet]
          exact Submodule.finrank_mono (le_inf hNA (hA'_range.symm ▸ le_sup_left))
        have hlt_A : A.1.projRange ⊓ A'.1.projRange < A.1.projRange :=
          lt_of_le_of_ne inf_le_left fun hEq ↦ by
            have hAA'_eq : A = A' := eq_of_le_of_projRank_eq
              (starProj_le_iff_projRange_le.mpr (hEq ▸ inf_le_right)) hA'_rank.symm
            exact hβM ⟨by rw [hAA'_eq, hA'_range]
                          exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self β),
              hβB⟩
        have hlt_rank : (projMeetS A A').1.projRank < A.1.projRank := by
          rw [ContinuousLinearMap.projRank_def, ContinuousLinearMap.projRank_def, val_projMeetS,
            ContinuousLinearMap.projRange_projMeet]
          exact finrank_lt_of_lt hlt_A
        rw [← ContinuousLinearMap.projRank_def] at hN_dim; omega
      set MB : Submodule ℂ H := M ⊔ (ℂ ∙ β) with hMB_def
      have hMβ_le : MB ≤ A'.1.projRange ⊓ B.1.projRange :=
        le_inf (hA'_range.symm ▸ sup_le (le_trans hMN le_sup_left) le_sup_right)
          (sup_le inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).mpr hβB))
      have hMβ_inf : M ⊓ (ℂ ∙ β) = ⊥ :=
        le_bot_iff.mp ((inf_le_inf_right _ hMN).trans hNβ_inf.le)
      have hMβ_dim : Module.finrank ℂ MB = (projMeetS A B).1.projRank + 1 := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq M (ℂ ∙ β)
        rwa [← hMB_def, hMβ_inf, finrank_bot, add_zero, hM_rank,
          finrank_span_singleton hβ_ne] at hmod
      have hA'B_ge : (projMeetS A B).1.projRank + 1 ≤ (projMeetS A' B).1.projRank := by
        rw [← hMβ_dim, ContinuousLinearMap.projRank_def, val_projMeetS,
          ContinuousLinearMap.projRange_projMeet]
        exact Submodule.finrank_mono hMβ_le
      exact (projRank_map_eq_of_adjacent hφ rfl hA'_rank hAA'_adj).trans
        (ih A' B (hA'_rank.trans hAB) (by omega))

private noncomputable def stdLowProj (k : ℕ) (hk : k ≤ Module.finrank ℂ H) : StarProj H :=
  let e := stdOrthonormalBasis ℂ H
  starProjOfSubmodule (Submodule.span ℂ (Set.range fun i : Fin k ↦ e (Fin.castLE hk i)))

private lemma projRank_stdLowProj (k : ℕ) (hk : k ≤ Module.finrank ℂ H) :
    (stdLowProj k hk).1.projRank = k := by
  let e := stdOrthonormalBasis ℂ H
  have hli : LinearIndependent ℂ (fun i : Fin k ↦ e (Fin.castLE hk i)) :=
    e.toBasis.linearIndependent.comp (Fin.castLE hk) (Fin.castLEEmb hk).injective
  dsimp only [stdLowProj]
  rw [projRank_starProjOfSubmodule, finrank_span_eq_card hli, Fintype.card_fin]

private lemma exists_spanning_pair_codim {m l : ℕ} (hm : m < Module.finrank ℂ H)
    (hl : l ≤ Module.finrank ℂ H) (hml : m ≤ l) :
    ∃ P₁ P₂ : StarProj H,
      P₁.1.projRank = Module.finrank ℂ H - m ∧ P₂.1.projRank = l ∧ projJoinS P₁ P₂ = 1 := by
  set n := Module.finrank ℂ H
  let e := stdOrthonormalBasis ℂ H
  let embHigh : Fin (n - m) → Fin n := fun i ↦ ⟨m + i.1, by omega⟩
  have hemb_inj : Function.Injective embHigh := fun i j h ↦ by
    ext; have hv := congrArg Fin.val h; dsimp [embHigh] at hv; omega
  let U₁ : Submodule ℂ H := Submodule.span ℂ (Set.range fun i : Fin (n - m) ↦ e (embHigh i))
  have hli₁ : LinearIndependent ℂ (fun i : Fin (n - m) ↦ e (embHigh i)) :=
    e.toBasis.linearIndependent.comp embHigh hemb_inj
  refine ⟨starProjOfSubmodule U₁, stdLowProj l hl, ?_, projRank_stdLowProj l hl, ?_⟩
  · rw [projRank_starProjOfSubmodule, finrank_span_eq_card hli₁, Fintype.card_fin]
  · rw [starProj_ext_projRange]
    simp only [val_projJoinS, ContinuousLinearMap.projRange_projJoin, val_starProjOfSubmodule,
      stdLowProj, ContinuousLinearMap.projRange_starProjection, val_one_starProj,
      ContinuousLinearMap.projRange_one]
    rw [eq_top_iff, ← e.toBasis.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hjm : j.1 < m
    · exact Submodule.mem_sup_right
        (Submodule.subset_span ⟨⟨j.1, by omega⟩, congrArg e (by ext; simp)⟩)
    · exact Submodule.mem_sup_left
        (Submodule.subset_span ⟨⟨j.1 - m, by omega⟩, congrArg e (by ext; dsimp [embHigh]; omega)⟩)

/-- Every surjective map `φ : StarProj H → StarProj H` that shrinks pairwise joint spectra
preserves the rank of every orthogonal projection. -/
theorem projRank_map_eq_of_isJointSpectrumShrinking {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) (P : StarProj H) :
    (φ P).1.projRank = P.1.projRank := by
  set n := Module.finrank ℂ H with hn_def
  let g : Fin (n + 1) → Fin (n + 1) := fun k ↦
    ⟨(φ (stdLowProj k.1 (Nat.le_of_lt_succ k.2))).1.projRank,
      Nat.lt_succ_of_le (ContinuousLinearMap.projRank_le_finrank _)⟩
  have hg_spec : ∀ Q : StarProj H,
      (φ Q).1.projRank =
        (g ⟨Q.1.projRank, Nat.lt_succ_of_le (ContinuousLinearMap.projRank_le_finrank _)⟩).1 :=
    fun Q ↦ projRank_map_eq_of_projRank_eq hφ
      (projRank_stdLowProj Q.1.projRank (ContinuousLinearMap.projRank_le_finrank _)).symm
  have hg_surj : Function.Surjective g := fun m ↦ by
    obtain ⟨Q, hQ⟩ := hsurj (stdLowProj m.1 (Nat.le_of_lt_succ m.2))
    refine ⟨⟨Q.1.projRank, Nat.lt_succ_of_le (ContinuousLinearMap.projRank_le_finrank _)⟩, ?_⟩
    ext; have hs := hg_spec Q; rw [hQ, projRank_stdLowProj] at hs; exact hs.symm
  have hg_inj : Function.Injective g := Finite.injective_iff_surjective.mpr hg_surj
  have hg_compl : ∀ k : Fin (n + 1), (g k).1 + (g ⟨n - k.1, by omega⟩).1 = n := fun k ↦ by
    let R := stdLowProj k.1 (Nat.le_of_lt_succ k.2)
    have hR : R.1.projRank = k.1 := projRank_stdLowProj k.1 (Nat.le_of_lt_succ k.2)
    have hRc : (projCompl R).1.projRank = n - k.1 := by rw [val_projCompl, R.2.projRank_one_sub, hR]
    obtain ⟨hj, hm⟩ := projJoinS_and_projMeetS_map_of_isJointSpectrumShrinking hφ
      (projJoinS_and_projMeetS_projCompl R).1 (projJoinS_and_projMeetS_projCompl R).2
    have hmod := projRank_projJoinS_add_projRank_projMeetS (φ R) (φ (projCompl R))
    rw [hj, hm, val_one_starProj, val_zero_starProj, ContinuousLinearMap.projRank_one,
      ContinuousLinearMap.projRank_zero, add_zero, ← hn_def] at hmod
    have hs1 := hg_spec R; have hs2 := hg_spec (projCompl R)
    have hk1 : (⟨R.1.projRank,
        Nat.lt_succ_of_le (ContinuousLinearMap.projRank_le_finrank _)⟩ : Fin (n + 1)) = k :=
      Fin.ext hR
    have hk2 : (⟨(projCompl R).1.projRank,
        Nat.lt_succ_of_le (ContinuousLinearMap.projRank_le_finrank _)⟩ : Fin (n + 1)) =
          ⟨n - k.1, by omega⟩ := Fin.ext hRc
    rw [hk1] at hs1; rw [hk2] at hs2; omega
  have hg_zero : (g ⟨0, Nat.zero_lt_succ n⟩).1 = 0 := by
    have h0k : (⟨(0 : StarProj H).1.projRank,
        Nat.lt_succ_of_le (ContinuousLinearMap.projRank_le_finrank _)⟩ : Fin (n + 1)) =
          ⟨0, Nat.zero_lt_succ n⟩ := by ext; simp
    have hs := hg_spec 0
    rw [h0k, map_zero_of_isJointSpectrumShrinking hφ, val_zero_starProj,
      ContinuousLinearMap.projRank_zero] at hs
    exact hs.symm
  have hg_n : (g ⟨n, Nat.lt_succ_self n⟩).1 = n := by
    have hc := hg_compl ⟨0, Nat.zero_lt_succ n⟩; simp only [Nat.sub_zero] at hc; omega
  have hg_id : ∀ m : ℕ, ∀ hm : m ≤ n, (g ⟨m, Nat.lt_succ_of_le hm⟩).1 = m := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases eq_or_lt_of_le hm with rfl | hmn
      · exact hg_n
      · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · exact hg_zero
        · set km : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
          have hnot_lt : ¬ (g km).1 < m := fun hlt ↦ by
            have hfix : g (g km) = g km := Fin.ext (ih (g km).1 hlt (Nat.le_of_lt_succ (g km).2))
            rw [hg_inj hfix] at hlt; exact Nat.lt_irrefl m hlt
          by_contra hne
          have hgt : m < (g km).1 := by omega
          obtain ⟨l, hl_eq⟩ := hg_surj km
          have hl_gt : m < l.1 := by
            by_contra hle
            rcases eq_or_lt_of_le (Nat.not_lt.mp hle) with hlm | hlt
            · have hlk : l = km := Fin.ext hlm
              rw [hlk] at hl_eq; rw [hl_eq] at hgt; exact Nat.lt_irrefl m hgt
            · have hlval : (g l).1 = l.1 := ih l.1 hlt (Nat.le_of_lt_succ l.2)
              rw [hl_eq] at hlval; exact Nat.ne_of_lt hlt hlval.symm
          obtain ⟨P₁, P₂, hP₁_rank, hP₂_rank, hP₁₂_join⟩ :=
            exists_spanning_pair_codim hmn (Nat.le_of_lt_succ l.2) hl_gt.le
          have hmap_join := projJoinS_map_eq_one_of_isJointSpectrumShrinking hφ hP₁₂_join
          have hmod := projRank_projJoinS_add_projRank_projMeetS (φ P₁) (φ P₂)
          rw [hmap_join, val_one_starProj, ContinuousLinearMap.projRank_one, ← hn_def] at hmod
          have hrank1 : (φ P₁).1.projRank = (g ⟨n - km.1, by omega⟩).1 :=
            (hg_spec P₁).trans (congrArg Fin.val (congrArg g (Fin.ext hP₁_rank)))
          have hrank2 : (φ P₂).1.projRank = m := by
            have hs := hg_spec P₂
            rw [show (⟨P₂.1.projRank,
                Nat.lt_succ_of_le (ContinuousLinearMap.projRank_le_finrank _)⟩ : Fin (n + 1)) = l
                from Fin.ext hP₂_rank, hl_eq] at hs
            exact hs
          have hc := hg_compl km
          have hs_le : (g km).1 ≤ n := Nat.le_of_lt_succ (g km).2
          omega
  rw [hg_spec P]
  exact hg_id P.1.projRank (ContinuousLinearMap.projRank_le_finrank _)

/-- Any surjective map `φ : StarProj H → StarProj H` shrinking pairwise joint spectra maps every
Grassmann space `{P | P.1.projRank = k}` onto itself. -/
theorem image_projRank_eq_of_isJointSpectrumShrinking {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) (k : ℕ) :
    φ '' {P : StarProj H | P.1.projRank = k} = {P : StarProj H | P.1.projRank = k} := by
  ext Q; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨P, rfl, rfl⟩; exact projRank_map_eq_of_isJointSpectrumShrinking hsurj hφ P
  · intro hQ; obtain ⟨P, rfl⟩ := hsurj Q
    exact ⟨P, (projRank_map_eq_of_isJointSpectrumShrinking hsurj hφ P).symm.trans hQ, rfl⟩

/-! ### Part 3: Codimension-one projections, infimum decompositions, and bijectivity -/

private lemma projIInfS_fin_one (R : Fin 1 → StarProj H) : projIInfS R = R 0 :=
  le_antisymm (projIInfS_le R 0) (le_projIInfS_iff.mpr fun i ↦ by fin_cases i; exact le_rfl)

private lemma projIInfS_castSucc_meet_last {m : ℕ} (R : Fin (m + 1) → StarProj H) :
    projIInfS R = projMeetS (projIInfS (fun i : Fin m ↦ R i.castSucc)) (R (Fin.last m)) := by
  refine le_antisymm ?_ ?_
  · rw [le_projMeetS_iff, le_projIInfS_iff]
    exact ⟨fun i ↦ projIInfS_le R i.castSucc, projIInfS_le R (Fin.last m)⟩
  · rw [le_projIInfS_iff]
    exact fun j ↦ Fin.lastCases (projMeetS_le_right _ _)
      (fun i ↦ le_trans (projMeetS_le_left _ _) (projIInfS_le _ i)) j

private lemma projIInfS_zero_meet_succ {m : ℕ} (R : Fin (m + 1) → StarProj H) :
    projIInfS R = projMeetS (R 0) (projIInfS (fun i : Fin m ↦ R i.succ)) := by
  refine le_antisymm ?_ ?_
  · rw [le_projMeetS_iff, le_projIInfS_iff]
    exact ⟨projIInfS_le R 0, fun i ↦ projIInfS_le R i.succ⟩
  · rw [le_projIInfS_iff]
    exact fun j ↦ Fin.cases (projMeetS_le_left _ _)
      (fun i ↦ le_trans (projMeetS_le_right _ _) (projIInfS_le _ i)) j

private lemma projIInfS_castSucc_meet_succ {s : ℕ} (hs : 1 ≤ s) (R : Fin (s + 1) → StarProj H) :
    projMeetS (projIInfS (fun i : Fin s ↦ R i.castSucc))
      (projIInfS (fun i : Fin s ↦ R i.succ)) = projIInfS R := by
  refine le_antisymm ?_ ?_
  · rw [le_projIInfS_iff]
    refine fun j ↦ Fin.lastCases ?_ (fun i ↦ le_trans (projMeetS_le_left _ _) (projIInfS_le _ i)) j
    have hi : (⟨s - 1, by omega⟩ : Fin s).succ = Fin.last s := by ext; simp; omega
    rw [← hi]; exact le_trans (projMeetS_le_right _ _) (projIInfS_le _ _)
  · rw [le_projMeetS_iff, le_projIInfS_iff, le_projIInfS_iff]
    exact ⟨fun i ↦ projIInfS_le R i.castSucc, fun i ↦ projIInfS_le R i.succ⟩

/-- Restriction of a surjective pairwise joint-spectrum shrinking map `φ` to the Grassmann space
`GrassmannProj H (finrank ℂ H - 1)` of codimension-one projections. -/
@[expose] noncomputable def codimOneMap {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ)
    (Q : GrassmannProj H (Module.finrank ℂ H - 1)) :
    GrassmannProj H (Module.finrank ℂ H - 1) :=
  ⟨φ Q.1, (projRank_map_eq_of_isJointSpectrumShrinking hsurj hφ Q.1).trans Q.2⟩

/-- Definitional unfolding of `codimOneMap`. -/
theorem codimOneMap_def {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ)
    (Q : GrassmannProj H (Module.finrank ℂ H - 1)) :
    codimOneMap hsurj hφ Q =
      ⟨φ Q.1, (projRank_map_eq_of_isJointSpectrumShrinking hsurj hφ Q.1).trans Q.2⟩ := rfl

@[simp, grind =] theorem val_codimOneMap {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ)
    (Q : GrassmannProj H (Module.finrank ℂ H - 1)) :
    (codimOneMap hsurj hφ Q).1 = φ Q.1 := rfl

section CodimOne

/-- If `Q` has codimension `1` (`Q.1.projRank = finrank ℂ H - 1`) and `φ P ≤ φ Q`, then
`P ≤ Q`. -/
theorem le_of_map_le_of_projRank_eq_finrank_sub_one {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) {P Q : StarProj H}
    (hQ : Q.1.projRank = Module.finrank ℂ H - 1) (hle : φ P ≤ φ Q) : P ≤ Q := by
  by_cases hnt : Nontrivial H
  · have hn_pos : 0 < Module.finrank ℂ H := Module.finrank_pos
    have hφQ_rank : (φ Q).1.projRank = Module.finrank ℂ H - 1 :=
      (projRank_map_eq_of_isJointSpectrumShrinking hsurj hφ Q).trans hQ
    have hjoin_map : projJoinS (φ P) (φ Q) = φ Q := le_iff_projJoinS_eq_right.mp hle
    have hφQ_ne1 : φ Q ≠ 1 := fun h1 ↦ by
      have := (projRank_eq_finrank_iff_starProj (φ Q)).mpr h1; omega
    have hPQ_lt := projRank_lt_finrank_of_ne_one (P := projJoinS P Q) fun h1 ↦
      hφQ_ne1 (hjoin_map ▸ projJoinS_map_eq_one_of_isJointSpectrumShrinking hφ h1)
    have hQ_le_join : Q ≤ projJoinS P Q := le_projJoinS_right P Q
    have hQ_le_rank : Q.1.projRank ≤ (projJoinS P Q).1.projRank :=
      Submodule.finrank_mono (starProj_le_iff_projRange_le.mp hQ_le_join)
    exact (eq_of_le_of_projRank_eq hQ_le_join (by omega)).symm ▸ le_projJoinS_left P Q
  · have hsub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
    exact le_of_eq (starProj_ext (Subsingleton.elim _ _))

/-- The restriction `codimOneMap hsurj hφ` of `φ` to `GrassmannProj H (finrank ℂ H - 1)` is
bijective. -/
theorem codimOneMap_bijective {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) :
    Function.Bijective (codimOneMap hsurj hφ) := by
  refine ⟨fun Q₁ Q₂ hEq ↦ ?_, fun R ↦ ?_⟩
  · have hval : φ Q₁.1 = φ Q₂.1 := congrArg Subtype.val hEq
    exact Subtype.ext (le_antisymm
      (le_of_map_le_of_projRank_eq_finrank_sub_one hsurj hφ Q₂.2 hval.le)
      (le_of_map_le_of_projRank_eq_finrank_sub_one hsurj hφ Q₁.2 hval.symm.le))
  · obtain ⟨Q, hQ⟩ := hsurj R.1
    refine ⟨⟨Q, ?_⟩, Subtype.ext hQ⟩
    have hr := projRank_map_eq_of_isJointSpectrumShrinking hsurj hφ Q
    rw [hQ, R.2] at hr; exact hr.symm

/-- `φ` maps `{P : StarProj H | P.1.projRank = finrank ℂ H - 1}` bijectively onto itself. -/
theorem bijOn_codimOne_of_isJointSpectrumShrinking {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) :
    Set.BijOn φ {P : StarProj H | P.1.projRank = Module.finrank ℂ H - 1}
      {P : StarProj H | P.1.projRank = Module.finrank ℂ H - 1} := by
  refine ⟨fun P hP ↦ (projRank_map_eq_of_isJointSpectrumShrinking hsurj hφ P).trans hP,
    fun P₁ hP₁ P₂ hP₂ hEq ↦ le_antisymm
      (le_of_map_le_of_projRank_eq_finrank_sub_one hsurj hφ hP₂ hEq.le)
      (le_of_map_le_of_projRank_eq_finrank_sub_one hsurj hφ hP₁ hEq.symm.le),
    fun Q hQ ↦ ?_⟩
  rw [← image_projRank_eq_of_isJointSpectrumShrinking hsurj hφ] at hQ
  exact hQ

/-- Bundled equivalence `Φ = φ|_{𝒫_{n-1}(H)}` on codimension-one projections. -/
@[expose] noncomputable def codimOneEquiv {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) :
    GrassmannProj H (Module.finrank ℂ H - 1) ≃ GrassmannProj H (Module.finrank ℂ H - 1) :=
  Equiv.ofBijective (codimOneMap hsurj hφ) (codimOneMap_bijective hsurj hφ)

@[simp] theorem codimOneEquiv_apply {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ)
    (Q : GrassmannProj H (Module.finrank ℂ H - 1)) :
    codimOneEquiv hsurj hφ Q = codimOneMap hsurj hφ Q := rfl

/-- Applying `φ` to the underlying projection of `(codimOneEquiv hsurj hφ).symm Q` recovers
`Q.1`. -/
theorem map_val_codimOneEquiv_symm {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ)
    (Q : GrassmannProj H (Module.finrank ℂ H - 1)) :
    φ ((codimOneEquiv hsurj hφ).symm Q).1 = Q.1 :=
  congrArg Subtype.val ((codimOneEquiv hsurj hφ).apply_symm_apply Q)

private lemma projRank_projMeetS_codimOne_ge (A : StarProj H)
    (B : GrassmannProj H (Module.finrank ℂ H - 1)) :
    A.1.projRank ≤ (projMeetS A B.1).1.projRank + 1 := by
  by_cases hnt : Nontrivial H
  · have hn_pos : 0 < Module.finrank ℂ H := Module.finrank_pos
    have hmod := projRank_projJoinS_add_projRank_projMeetS A B.1
    have hle_n := ContinuousLinearMap.projRank_le_finrank (projJoinS A B.1).1
    rw [B.2] at hmod; omega
  · have hsub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
    have h0 : A.1.projRank = 0 := by
      rw [Subsingleton.elim A 0, val_zero_starProj, ContinuousLinearMap.projRank_zero]
    omega

private lemma projRank_projIInfS_codimOne_ge :
    ∀ (m : ℕ) (Q : Fin m → GrassmannProj H (Module.finrank ℂ H - 1)),
      Module.finrank ℂ H ≤ (projIInfS (fun i ↦ (Q i).1)).1.projRank + m
  | 0, Q => by
    have htop : projIInfS (fun i : Fin 0 ↦ (Q i).1) = 1 := by rw [starProj_ext_projRange]; simp
    rw [htop, val_one_starProj, ContinuousLinearMap.projRank_one, add_zero]
  | m + 1, Q => by
    set P₀ := projIInfS (fun i : Fin m ↦ (Q i.castSucc).1) with hP₀_def
    have ih := projRank_projIInfS_codimOne_ge m (fun i ↦ Q i.castSucc)
    rw [← hP₀_def] at ih
    have hstep := projRank_projMeetS_codimOne_ge P₀ (Q (Fin.last m))
    rw [projIInfS_castSucc_meet_last (fun i ↦ (Q i).1), ← hP₀_def]; omega

/-- If `1 ≤ k ≤ finrank ℂ H`, `P` and `P'` have rank `finrank ℂ H - k` with `φ P' = P`, and
`P = ⨅ i, Q i` for codimension-one projections `Q₁, …, Qₖ`, then
`P' = ⨅ i, (codimOneEquiv hsurj hφ).symm (Q i)`. -/
theorem eq_projIInfS_codimOneEquiv_symm {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Module.finrank ℂ H) {P P' : StarProj H}
    (hP : P.1.projRank = Module.finrank ℂ H - k)
    (hP' : P'.1.projRank = Module.finrank ℂ H - k) (hφP' : φ P' = P)
    (Q : Fin k → GrassmannProj H (Module.finrank ℂ H - 1))
    (hPQ : P = projIInfS (fun i ↦ (Q i).1)) :
    P' = projIInfS (fun i ↦ ((codimOneEquiv hsurj hφ).symm (Q i)).1) := by
  induction k generalizing P P' with
  | zero => omega
  | succ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs1
    · rw [projIInfS_fin_one]
      let P'G : GrassmannProj H (Module.finrank ℂ H - 1) := ⟨P', hP'⟩
      have hmap_eq : codimOneEquiv hsurj hφ P'G = Q 0 :=
        Subtype.ext (hφP'.trans (hPQ.trans (projIInfS_fin_one _)))
      exact congrArg Subtype.val ((codimOneEquiv hsurj hφ).eq_symm_apply.mpr hmap_eq)
    · have hsn : s ≤ Module.finrank ℂ H := by omega
      set P₁ := projIInfS (fun i : Fin s ↦ (Q i.castSucc).1) with hP₁_def
      set P₂ := projIInfS (fun i : Fin s ↦ (Q i.succ).1) with hP₂_def
      have hP_meet1 : P = projMeetS P₁ (Q (Fin.last s)).1 :=
        hPQ.trans (projIInfS_castSucc_meet_last (fun i ↦ (Q i).1))
      have hP_meet2 : P = projMeetS (Q 0).1 P₂ :=
        hPQ.trans (projIInfS_zero_meet_succ (fun i ↦ (Q i).1))
      have hP₁_rank : P₁.1.projRank = Module.finrank ℂ H - s := by
        have hge := projRank_projIInfS_codimOne_ge s (fun i ↦ Q i.castSucc)
        have hle := projRank_projMeetS_codimOne_ge P₁ (Q (Fin.last s))
        rw [← hP₁_def] at hge; rw [← hP_meet1, hP] at hle; omega
      have hP₂_rank : P₂.1.projRank = Module.finrank ℂ H - s := by
        have hge := projRank_projIInfS_codimOne_ge s (fun i ↦ Q i.succ)
        have hle := projRank_projMeetS_codimOne_ge P₂ (Q 0)
        rw [← hP₂_def] at hge; rw [projMeetS_comm, ← hP_meet2, hP] at hle; omega
      have hP₁₂_meet : projMeetS P₁ P₂ = P := by
        rw [hPQ, hP₁_def, hP₂_def]; exact projIInfS_castSucc_meet_succ hs1 (fun j ↦ (Q j).1)
      have hP₁_ne_P₂ : P₁ ≠ P₂ := fun hEq ↦ by
        have hPP₁ : P = P₁ := by rw [← hP₁₂_meet, hEq, projMeetS_idem]
        rw [hPP₁, hP₁_rank] at hP; omega
      obtain ⟨P₁', hφP₁'⟩ := hsurj P₁
      obtain ⟨P₂', hφP₂'⟩ := hsurj P₂
      have hP₁'_rank : P₁'.1.projRank = Module.finrank ℂ H - s :=
        (projRank_map_eq_of_isJointSpectrumShrinking hsurj hφ P₁').symm.trans (hφP₁' ▸ hP₁_rank)
      have hP₂'_rank : P₂'.1.projRank = Module.finrank ℂ H - s :=
        (projRank_map_eq_of_isJointSpectrumShrinking hsurj hφ P₂').symm.trans (hφP₂' ▸ hP₂_rank)
      have hP₁'_eq := ih hs1 hsn hP₁_rank hP₁'_rank hφP₁' (fun i ↦ Q i.castSucc) hP₁_def
      have hP₂'_eq := ih hs1 hsn hP₂_rank hP₂'_rank hφP₂' (fun i ↦ Q i.succ) hP₂_def
      have hP₁'_ne_P₂' : P₁' ≠ P₂' := fun hEq ↦ hP₁_ne_P₂ (hφP₁' ▸ hφP₂' ▸ congrArg φ hEq)
      have hP'_le_all : ∀ j : Fin (s + 1), P' ≤ ((codimOneEquiv hsurj hφ).symm (Q j)).1 :=
        fun j ↦ le_of_map_le_of_projRank_eq_finrank_sub_one hsurj hφ
          ((codimOneEquiv hsurj hφ).symm (Q j)).2 <| by
            rw [hφP', map_val_codimOneEquiv_symm hsurj hφ (Q j), hPQ]; exact projIInfS_le _ j
      set M' :=
        projIInfS (fun j : Fin (s + 1) ↦ ((codimOneEquiv hsurj hφ).symm (Q j)).1) with hM'_def
      have hM'_eq : projMeetS P₁' P₂' = M' := by
        rw [hP₁'_eq, hP₂'_eq, hM'_def]
        exact projIInfS_castSucc_meet_succ hs1
          (fun j ↦ ((codimOneEquiv hsurj hφ).symm (Q j)).1)
      have hP'_le_M' : P' ≤ M' := le_projIInfS_iff.mpr hP'_le_all
      have hM'_lt_P₁' : M'.1.projRank < P₁'.1.projRank := by
        have hM'_le_P₁' : M' ≤ P₁' := hM'_eq ▸ projMeetS_le_left P₁' P₂'
        refine lt_of_le_of_ne (Submodule.finrank_mono (starProj_le_iff_projRange_le.mp hM'_le_P₁'))
          fun hEq_r ↦ hP₁'_ne_P₂' ?_
        have hMP₁ : M' = P₁' := eq_of_le_of_projRank_eq hM'_le_P₁' hEq_r
        exact eq_of_le_of_projRank_eq (hMP₁ ▸ hM'_eq ▸ projMeetS_le_right P₁' P₂')
          (hP₁'_rank.trans hP₂'_rank.symm)
      have hP'_le_M'_rank : P'.1.projRank ≤ M'.1.projRank :=
        Submodule.finrank_mono (starProj_le_iff_projRange_le.mp hP'_le_M')
      exact eq_of_le_of_projRank_eq hP'_le_M' (by omega)

end CodimOne

/-- Every surjective map `φ : StarProj H → StarProj H` that shrinks pairwise joint spectra is
bijective. -/
theorem bijective_of_isJointSpectrumShrinking {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) :
    Function.Bijective φ := by
  refine ⟨?_, hsurj⟩
  by_cases hnt : Nontrivial H
  · intro P₁ P₂ hEq
    set P := φ P₂ with hP_def
    by_cases hP1 : P = 1
    · have hr₁ : P₁.1.projRank = Module.finrank ℂ H := by
        rw [← projRank_map_eq_of_isJointSpectrumShrinking hsurj hφ P₁, hEq, hP1,
          val_one_starProj, ContinuousLinearMap.projRank_one]
      have hr₂ : P₂.1.projRank = Module.finrank ℂ H := by
        rw [← projRank_map_eq_of_isJointSpectrumShrinking hsurj hφ P₂, ← hP_def, hP1,
          val_one_starProj, ContinuousLinearMap.projRank_one]
      rw [(projRank_eq_finrank_iff_starProj P₁).mp hr₁,
        (projRank_eq_finrank_iff_starProj P₂).mp hr₂]
    · have hP_lt := projRank_lt_finrank_of_ne_one hP1
      let k := Module.finrank ℂ H - P.1.projRank
      have hk1 : 1 ≤ k := by omega
      have hkn : k ≤ Module.finrank ℂ H := Nat.sub_le _ _
      have hP_rank : P.1.projRank = Module.finrank ℂ H - k := by omega
      have hP₁_rank : P₁.1.projRank = Module.finrank ℂ H - k :=
        (projRank_map_eq_of_isJointSpectrumShrinking hsurj hφ P₁).symm.trans (hEq ▸ hP_rank)
      have hP₂_rank : P₂.1.projRank = Module.finrank ℂ H - k :=
        (projRank_map_eq_of_isJointSpectrumShrinking hsurj hφ P₂).symm.trans (hP_def ▸ hP_rank)
      obtain ⟨Qraw, hQproj, hQrank, hPQraw⟩ := P.2.exists_eq_projIInf_codimOne
      let Q : Fin k → GrassmannProj H (Module.finrank ℂ H - 1) :=
        fun i ↦ ⟨⟨Qraw i, hQproj i⟩, hQrank i⟩
      have hPQ : P = projIInfS (fun i ↦ (Q i).1) := starProj_ext hPQraw
      exact (eq_projIInfS_codimOneEquiv_symm hsurj hφ hk1 hkn hP_rank hP₁_rank hEq Q hPQ).trans
        (eq_projIInfS_codimOneEquiv_symm hsurj hφ hk1 hkn hP_rank hP₂_rank hP_def.symm Q hPQ).symm
  · have hsub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
    exact fun _ _ _ ↦ starProj_ext (Subsingleton.elim _ _)

/-- A surjective pairwise joint-spectrum shrinking map `φ : StarProj H → StarProj H` packaged as
an equivalence `StarProj H ≃ StarProj H`. -/
@[expose] noncomputable def shrinkingEquiv {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) :
    StarProj H ≃ StarProj H :=
  Equiv.ofBijective φ (bijective_of_isJointSpectrumShrinking hsurj hφ)

@[simp] theorem shrinkingEquiv_apply {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) (P : StarProj H) :
    shrinkingEquiv hsurj hφ P = φ P := rfl

/-- Applying `φ` to `(shrinkingEquiv hsurj hφ).symm P` recovers `P`. -/
theorem apply_shrinkingEquiv_symm {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) (P : StarProj H) :
    φ ((shrinkingEquiv hsurj hφ).symm P) = P :=
  (shrinkingEquiv hsurj hφ).apply_symm_apply P

@[simp] theorem shrinkingEquiv_symm_apply {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) (P : StarProj H) :
    (shrinkingEquiv hsurj hφ).symm (φ P) = P :=
  (shrinkingEquiv hsurj hφ).symm_apply_apply P

@[simp] theorem shrinkingEquiv_symm_one {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) :
    (shrinkingEquiv hsurj hφ).symm 1 = 1 :=
  (shrinkingEquiv hsurj hφ).symm_apply_eq.mpr (map_one_of_isJointSpectrumShrinking hφ).symm

@[simp] theorem shrinkingEquiv_symm_zero {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) :
    (shrinkingEquiv hsurj hφ).symm 0 = 0 :=
  (shrinkingEquiv hsurj hφ).symm_apply_eq.mpr (map_zero_of_isJointSpectrumShrinking hφ).symm

@[simp] theorem projRank_shrinkingEquiv_symm {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) (P : StarProj H) :
    ((shrinkingEquiv hsurj hφ).symm P).1.projRank = P.1.projRank := by
  have h := projRank_map_eq_of_isJointSpectrumShrinking hsurj hφ
    ((shrinkingEquiv hsurj hφ).symm P)
  rw [apply_shrinkingEquiv_symm hsurj hφ P] at h; exact h.symm

/-! ### Part 4: Lattice isomorphism and pairwise joint-spectrum preservation -/

private lemma exists_codimOne_family (R : StarProj H) :
    ∃ (m : ℕ) (F : Fin m → StarProj H),
      (∀ i, (F i).1.projRank = Module.finrank ℂ H - 1) ∧ projIInfS F = R := by
  obtain ⟨Fraw, hFproj, hFrank, hRFraw⟩ := R.2.exists_eq_projIInf_codimOne
  exact ⟨Module.finrank ℂ H - R.1.projRank, fun i ↦ ⟨Fraw i, hFproj i⟩, hFrank,
    (starProj_ext hRFraw).symm⟩

private lemma projIInfS_sum_elim {α β : Type*} (A : α → StarProj H) (B : β → StarProj H) :
    projIInfS (Sum.elim A B) = projMeetS (projIInfS A) (projIInfS B) := by
  refine le_antisymm ?_ ?_
  · rw [le_projMeetS_iff, le_projIInfS_iff, le_projIInfS_iff]
    exact ⟨fun i ↦ projIInfS_le (Sum.elim A B) (Sum.inl i),
      fun j ↦ projIInfS_le (Sum.elim A B) (Sum.inr j)⟩
  · rw [le_projIInfS_iff]
    rintro (i | j)
    · exact le_trans (projMeetS_le_left _ _) (projIInfS_le A i)
    · exact le_trans (projMeetS_le_right _ _) (projIInfS_le B j)

private lemma exists_fin_codimOne_subfamily {Ω : Type*} [Nonempty Ω]
    {P : StarProj H} {Q : Ω → StarProj H}
    (hQ : ∀ ω, (Q ω).1.projRank = Module.finrank ℂ H - 1)
    (hPQ : projIInfS Q = P) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Module.finrank ℂ H)
    (hP : P.1.projRank = Module.finrank ℂ H - k) :
    ∃ idx : Fin k → Ω, P = projIInfS (fun i ↦ Q (idx i)) := by
  suffices ∀ m : ℕ, 1 ≤ m → m ≤ k →
      ∃ idx : Fin m → Ω,
        (projIInfS (fun i ↦ Q (idx i))).1.projRank = Module.finrank ℂ H - m by
    obtain ⟨idx, hrank⟩ := this k hk1 le_rfl
    have hle : P ≤ projIInfS (fun i ↦ Q (idx i)) := by
      rw [← hPQ, le_projIInfS_iff]; exact fun i ↦ projIInfS_le Q (idx i)
    exact ⟨idx, eq_of_le_of_projRank_eq hle (hP.trans hrank.symm)⟩
  intro m hm1 hmk; induction m with
  | zero => omega
  | succ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · obtain ⟨ω₀⟩ := ‹Nonempty Ω›
      exact ⟨fun _ ↦ ω₀, by rw [projIInfS_fin_one, hQ ω₀]⟩
    · obtain ⟨idx₀, hrank₀⟩ := ih hs_pos (by omega)
      set R := projIInfS (fun i ↦ Q (idx₀ i)) with hR_def
      have hnot_le : ¬ R ≤ P := fun hle ↦ by
        have hr : R.1.projRank ≤ P.1.projRank :=
          Submodule.finrank_mono (starProj_le_iff_projRange_le.mp hle)
        omega
      rw [← hPQ, le_projIInfS_iff] at hnot_le; push Not at hnot_le
      obtain ⟨ω', hnot_le'⟩ := hnot_le
      have hjoin_full : (projJoinS R (Q ω')).1.projRank = Module.finrank ℂ H := by
        have hQle : Q ω' ≤ projJoinS R (Q ω') := le_projJoinS_right R (Q ω')
        have hle_r : (Q ω').1.projRank ≤ (projJoinS R (Q ω')).1.projRank :=
          Submodule.finrank_mono (starProj_le_iff_projRange_le.mp hQle)
        have hle_n := ContinuousLinearMap.projRank_le_finrank (projJoinS R (Q ω')).1
        have hne_Q : (projJoinS R (Q ω')).1.projRank ≠ (Q ω').1.projRank := fun hEq_r ↦
          hnot_le' ((eq_of_le_of_projRank_eq hQle hEq_r.symm) ▸ le_projJoinS_left R (Q ω'))
        rw [hQ ω'] at hle_r hne_Q; omega
      have hmod := projRank_projJoinS_add_projRank_projMeetS R (Q ω')
      rw [hjoin_full, hrank₀, hQ ω'] at hmod
      let idx' : Fin (s + 1) → Ω := Fin.snoc idx₀ ω'
      refine ⟨idx', ?_⟩
      rw [projIInfS_castSucc_meet_last (fun j ↦ Q (idx' j))]
      simp only [idx', Fin.snoc_castSucc, Fin.snoc_last, ← hR_def]
      omega

/-- If `P ≠ 1` and `P = ⨅ ω, Q ω` for a family `Q : Ω → StarProj H` of codimension-one
projections, then `(shrinkingEquiv hsurj hφ).symm P = ⨅ ω, (shrinkingEquiv hsurj hφ).symm (Q ω)`. -/
theorem shrinkingEquiv_symm_eq_projIInfS_of_codimOne {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) {Ω : Type*}
    {P : StarProj H} (hP : P ≠ 1) {Q : Ω → StarProj H}
    (hQ : ∀ ω, (Q ω).1.projRank = Module.finrank ℂ H - 1) (hPQ : projIInfS Q = P) :
    (shrinkingEquiv hsurj hφ).symm P =
      projIInfS (fun ω ↦ (shrinkingEquiv hsurj hφ).symm (Q ω)) := by
  have hnt : Nontrivial H := by
    by_contra hnot
    have hsub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnot
    exact hP (starProj_ext (Subsingleton.elim _ _))
  have hne_empty : Nonempty Ω := by
    by_contra hnot
    have hempty : IsEmpty Ω := not_nonempty_iff.mp hnot
    have htop : projIInfS Q = 1 := by rw [starProj_ext_projRange]; simp
    exact hP (hPQ ▸ htop)
  let e := shrinkingEquiv hsurj hφ
  have hle_iinf : e.symm P ≤ projIInfS (fun ω ↦ e.symm (Q ω)) := le_projIInfS_iff.mpr fun ω ↦ by
    refine le_of_map_le_of_projRank_eq_finrank_sub_one hsurj hφ
      ((projRank_shrinkingEquiv_symm hsurj hφ (Q ω)).trans (hQ ω)) ?_
    rw [apply_shrinkingEquiv_symm hsurj hφ P, apply_shrinkingEquiv_symm hsurj hφ (Q ω)]
    exact hPQ ▸ projIInfS_le Q ω
  have hP_lt := projRank_lt_finrank_of_ne_one hP
  let k := Module.finrank ℂ H - P.1.projRank
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ Module.finrank ℂ H := Nat.sub_le _ _
  have hP_rank : P.1.projRank = Module.finrank ℂ H - k := by omega
  obtain ⟨idx, hidx⟩ := exists_fin_codimOne_subfamily hQ hPQ hk1 hkn hP_rank
  let QG : Fin k → GrassmannProj H (Module.finrank ℂ H - 1) := fun i ↦ ⟨Q (idx i), hQ (idx i)⟩
  have hP'_eq := eq_projIInfS_codimOneEquiv_symm hsurj hφ hk1 hkn hP_rank
    ((projRank_shrinkingEquiv_symm hsurj hφ P).trans hP_rank)
    (apply_shrinkingEquiv_symm hsurj hφ P) QG hidx
  have hcodim_symm : ∀ i : Fin k,
      ((codimOneEquiv hsurj hφ).symm (QG i)).1 = e.symm (Q (idx i)) := fun i ↦
    (bijective_of_isJointSpectrumShrinking hsurj hφ).1 <| by
      rw [map_val_codimOneEquiv_symm hsurj hφ (QG i), apply_shrinkingEquiv_symm hsurj hφ]
  simp only [hcodim_symm] at hP'_eq
  exact le_antisymm hle_iinf
    (hP'_eq ▸ le_projIInfS_iff.mpr fun i ↦ projIInfS_le (fun ω ↦ e.symm (Q ω)) (idx i))

/-- `(shrinkingEquiv hsurj hφ).symm` preserves binary meets `P ∧ Q`. -/
theorem shrinkingEquiv_symm_projMeetS {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) (P Q : StarProj H) :
    (shrinkingEquiv hsurj hφ).symm (projMeetS P Q) =
      projMeetS ((shrinkingEquiv hsurj hφ).symm P) ((shrinkingEquiv hsurj hφ).symm Q) := by
  by_cases hP1 : P = 1
  · simp [hP1]
  · by_cases hQ1 : Q = 1
    · simp [hQ1]
    · have hPQ1 : projMeetS P Q ≠ 1 :=
        fun h1 ↦ hP1 (le_antisymm (starProj_le_one P) (h1 ▸ projMeetS_le_left P Q))
      obtain ⟨mA, A, hArank, hPA⟩ := exists_codimOne_family P
      obtain ⟨mB, B, hBrank, hQB⟩ := exists_codimOne_family Q
      have hPQ_AB : projIInfS (Sum.elim A B) = projMeetS P Q := by
        rw [projIInfS_sum_elim, hPA, hQB]
      have hAB_rank : ∀ s, (Sum.elim A B s).1.projRank = Module.finrank ℂ H - 1 := by
        rintro (i | j); exacts [hArank i, hBrank j]
      rw [shrinkingEquiv_symm_eq_projIInfS_of_codimOne hsurj hφ hPQ1 hAB_rank hPQ_AB,
        shrinkingEquiv_symm_eq_projIInfS_of_codimOne hsurj hφ hP1 hArank hPA,
        shrinkingEquiv_symm_eq_projIInfS_of_codimOne hsurj hφ hQ1 hBrank hQB,
        ← projIInfS_sum_elim]
      congr 1; ext (i | j) <;> rfl

/-- The inverse `(shrinkingEquiv hsurj hφ).symm` is order-preserving on `StarProj H`. -/
theorem shrinkingEquiv_symm_mono {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ)
    {P Q : StarProj H} (hle : P ≤ Q) :
    (shrinkingEquiv hsurj hφ).symm P ≤ (shrinkingEquiv hsurj hφ).symm Q := by
  rw [le_iff_projMeetS_eq_left] at hle ⊢
  rw [← shrinkingEquiv_symm_projMeetS hsurj hφ P Q, hle]

/-- `(shrinkingEquiv hsurj hφ).symm` preserves binary joins `P ∨ Q`. -/
theorem shrinkingEquiv_symm_projJoinS {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) (P Q : StarProj H) :
    (shrinkingEquiv hsurj hφ).symm (projJoinS P Q) =
      projJoinS ((shrinkingEquiv hsurj hφ).symm P) ((shrinkingEquiv hsurj hφ).symm Q) := by
  let e := shrinkingEquiv hsurj hφ
  have hle : projJoinS (e.symm P) (e.symm Q) ≤ e.symm (projJoinS P Q) :=
    projJoinS_le_iff.mpr ⟨shrinkingEquiv_symm_mono hsurj hφ (le_projJoinS_left P Q),
      shrinkingEquiv_symm_mono hsurj hφ (le_projJoinS_right P Q)⟩
  have hm1 := projRank_projJoinS_add_projRank_projMeetS (e.symm P) (e.symm Q)
  have hm2 := projRank_projJoinS_add_projRank_projMeetS P Q
  rw [← shrinkingEquiv_symm_projMeetS hsurj hφ P Q] at hm1
  simp only [e, projRank_shrinkingEquiv_symm] at hm1
  have hrank_eq :
      (projJoinS (e.symm P) (e.symm Q)).1.projRank = (e.symm (projJoinS P Q)).1.projRank := by
    simp only [e, projRank_shrinkingEquiv_symm]; omega
  exact (eq_of_le_of_projRank_eq hle hrank_eq).symm

/-- Every surjective pairwise joint-spectrum shrinking map `φ` preserves binary meets `P ∧ Q`. -/
theorem map_projMeetS_of_isJointSpectrumShrinking {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) (P Q : StarProj H) :
    φ (projMeetS P Q) = projMeetS (φ P) (φ Q) :=
  (shrinkingEquiv hsurj hφ).symm.injective <| by
    simpa using (shrinkingEquiv_symm_projMeetS hsurj hφ (φ P) (φ Q)).symm

/-- Every surjective pairwise joint-spectrum shrinking map `φ` preserves binary joins `P ∨ Q`. -/
theorem map_projJoinS_of_isJointSpectrumShrinking {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) (P Q : StarProj H) :
    φ (projJoinS P Q) = projJoinS (φ P) (φ Q) :=
  (shrinkingEquiv hsurj hφ).symm.injective <| by
    simpa using (shrinkingEquiv_symm_projJoinS hsurj hφ (φ P) (φ Q)).symm

/-- Every surjective pairwise joint-spectrum shrinking map `φ` is an order isomorphism:
`φ P ≤ φ Q ↔ P ≤ Q`. -/
theorem map_le_map_iff_of_isJointSpectrumShrinking {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) (P Q : StarProj H) :
    φ P ≤ φ Q ↔ P ≤ Q := by
  rw [le_iff_projMeetS_eq_left, le_iff_projMeetS_eq_left,
    ← map_projMeetS_of_isJointSpectrumShrinking hsurj hφ P Q]
  exact (bijective_of_isJointSpectrumShrinking hsurj hφ).1.eq_iff

/-- Every surjective pairwise joint-spectrum shrinking map `φ` preserves indexed suprema
`⨆ i, P i`. -/
theorem map_projISupS_of_isJointSpectrumShrinking {ι : Type*} {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) (P : ι → StarProj H) :
    φ (projISupS P) = projISupS (fun i ↦ φ (P i)) := by
  refine le_antisymm ?_ (projISupS_le_iff.mpr fun i ↦
    (map_le_map_iff_of_isJointSpectrumShrinking hsurj hφ _ _).mpr (le_projISupS P i))
  obtain ⟨R, hR⟩ := hsurj (projISupS (fun i ↦ φ (P i)))
  rw [← hR, map_le_map_iff_of_isJointSpectrumShrinking hsurj hφ, projISupS_le_iff]
  intro i
  rw [← map_le_map_iff_of_isJointSpectrumShrinking hsurj hφ, hR]
  exact le_projISupS (fun j ↦ φ (P j)) i

/-- Every surjective pairwise joint-spectrum shrinking map `φ` preserves indexed infima
`⨅ i, P i`. -/
theorem map_projIInfS_of_isJointSpectrumShrinking {ι : Type*} {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) (P : ι → StarProj H) :
    φ (projIInfS P) = projIInfS (fun i ↦ φ (P i)) := by
  refine le_antisymm (le_projIInfS_iff.mpr fun i ↦
    (map_le_map_iff_of_isJointSpectrumShrinking hsurj hφ _ _).mpr (projIInfS_le P i)) ?_
  obtain ⟨R, hR⟩ := hsurj (projIInfS (fun i ↦ φ (P i)))
  rw [← hR, map_le_map_iff_of_isJointSpectrumShrinking hsurj hφ, le_projIInfS_iff]
  intro i
  rw [← map_le_map_iff_of_isJointSpectrumShrinking hsurj hφ, hR]
  exact projIInfS_le (fun j ↦ φ (P j)) i

/-- Every surjective map `φ : StarProj H → StarProj H` on a finite-dimensional complex Hilbert
space that shrinks the joint spectrum of every pair of orthogonal projections preserves the joint
spectrum of every pair of orthogonal projections. -/
theorem isJointSpectrumPreserving_two_of_isJointSpectrumShrinking {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ) :
    IsJointSpectrumPreserving 2 φ := by
  rw [isJointSpectrumPreserving_two_iff]
  intro P Q
  by_cases hnt : Nontrivial H
  · have hinj := (bijective_of_isJointSpectrumShrinking hsurj hφ).1
    have h1_iff : ∀ R : StarProj H, (φ R).1 = 1 ↔ R.1 = 1 := fun R ↦ by
      rw [← val_one_starProj, ← starProj_ext_iff, ← starProj_ext_iff]
      exact ⟨fun h ↦ hinj (h.trans (map_one_of_isJointSpectrumShrinking hφ).symm),
        fun h ↦ by rw [h, map_one_of_isJointSpectrumShrinking hφ]⟩
    have h0_iff : ∀ R : StarProj H, (φ R).1 = 0 ↔ R.1 = 0 := fun R ↦ by
      rw [← val_zero_starProj, ← starProj_ext_iff, ← starProj_ext_iff]
      exact ⟨fun h ↦ hinj (h.trans (map_zero_of_isJointSpectrumShrinking hφ).symm),
        fun h ↦ by rw [h, map_zero_of_isJointSpectrumShrinking hφ]⟩
    exact (φ P).2.jointSpectrum_pair_eq_of_iff (φ Q).2 P.2 Q.2 (h1_iff P) (h1_iff Q)
      (by
        change (projJoinS (φ P) (φ Q)).1 = 1 ↔ (projJoinS P Q).1 = 1
        rw [← map_projJoinS_of_isJointSpectrumShrinking hsurj hφ P Q]
        exact h1_iff (projJoinS P Q))
      (fun _ ↦ by
        change (projMeetS (φ P) (φ Q)).1 = 0 ↔ (projMeetS P Q).1 = 0
        rw [← map_projMeetS_of_isJointSpectrumShrinking hsurj hφ P Q]
        exact h0_iff (projMeetS P Q))
  · have hsub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
    have hu : ∀ T : H →L[ℂ] H, IsUnit T :=
      fun T ↦ ⟨⟨T, T, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩
    ext c; simp only [Algebra.mem_jointSpectrum_iff]; exact not_congr ⟨fun _ ↦ hu _, fun _ ↦ hu _⟩

end BasicShrinking

end Papers.arxiv_2212_12895
