module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wenhua Qian, Dandan Xiao, Tanghong Tao, Wenming Wu, and Xin Yi, "Joint spectrum shrinking maps
on projections", arXiv:2212.12895 (arXiv:2212.12895v1), https://arxiv.org/abs/2212.12895.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2212_12895.LatticeIso

/-!
# Orthogonality Preservation and Unitary-Antiunitary Rigidity

For a finite-dimensional complex Hilbert space `H`, any surjective map `φ : StarProj H → StarProj H`
that shrinks the joint spectrum of every triple of orthogonal projections preserves orthogonality
(`P Q = 0 → φ(P) φ(Q) = 0`) and orthocomplements. When an induced projection map
`inducedProjMap α β f` preserves orthogonality of rank-one (or arbitrary) projections, the basis `β`
is mutually orthogonal with constant norm and normalizes to an orthonormal basis `β'` inducing the
same projection map; when `2 ≤ Module.finrank ℂ H`, the ring automorphism `f : ℂ ≃+* ℂ` is either
the identity or complex conjugation, so `inducedProjMap α β f` is realized by unitary conjugation
`P ↦ U^* P U` or antiunitary conjugation `P ↦ U^* P U`.

## Main declarations

* `Papers.arxiv_2212_12895.preserves_orthogonality_of_isJointSpectrumShrinking_three`,
  `Papers.arxiv_2212_12895.map_projCompl_of_isJointSpectrumShrinking_three`,
  `Papers.arxiv_2212_12895.mul_map_eq_zero_iff_of_isJointSpectrumShrinking_three`: orthogonality
  and orthocomplement preservation for surjective maps shrinking `3`-tuple joint spectra.
* `Papers.arxiv_2212_12895.rankOneStarProj_mul_eq_zero_iff`,
  `Papers.arxiv_2212_12895.pairwise_orthogonal_of_inducedRankOneProjMap_preserves_orth`,
  `Papers.arxiv_2212_12895.pairwise_orthogonal_of_inducedProjMap_preserves_orth`: pairwise
  orthogonality of the target basis `β` when `inducedProjMap α β f` preserves orthogonality.
* `Papers.arxiv_2212_12895.norm_eq_of_inducedRankOneProjMap_preserves_orth`,
  `Papers.arxiv_2212_12895.norm_eq_of_inducedProjMap_preserves_orth`,
  `Papers.arxiv_2212_12895.orthonormalBasis_of_inducedRankOneProjMap_preserves_orth`,
  `Papers.arxiv_2212_12895.orthonormalBasis_of_inducedProjMap_preserves_orth`: equality of norms
  `‖β i‖ = ‖β j‖` and rescaling of `β` to an orthonormal basis `β'` with
  `inducedProjMap α β'.toBasis f = inducedProjMap α β f`.
* `Papers.arxiv_2212_12895.ringAut_eq_id_or_conj_of_inducedRankOneProjMap_preserves_orth`,
  `Papers.arxiv_2212_12895.ringAut_eq_id_or_conj_of_inducedProjMap_preserves_orth`,
  `Papers.arxiv_2212_12895.ringAut_eq_id_or_conj_of_inducedProjMap_shrinking_three`: rigidity of
  `f : ℂ ≃+* ℂ` (`(∀ z, f z = z) ∨ (∀ z, f z = star z)`) when `2 ≤ Module.finrank ℂ H`.
* `Papers.arxiv_2212_12895.complexConjRingEquiv`,
  `Papers.arxiv_2212_12895.basisAntiunitaryEquiv`,
  `Papers.arxiv_2212_12895.inducedProjMap_eq_unitaryConjStarProj`,
  `Papers.arxiv_2212_12895.inducedProjMap_eq_unitaryStarConj`,
  `Papers.arxiv_2212_12895.inducedProjMap_eq_antiunitaryConjStarProj`,
  `Papers.arxiv_2212_12895.inducedProjMap_eq_antiunitaryConj`: explicit unitary and antiunitary
  realizations of `inducedProjMap α β.toBasis f` for `f = id` and `f = star`.
* `Papers.arxiv_2212_12895.unitary_or_antiunitary_of_inducedRankOneProjMap_preserves_orth`,
  `Papers.arxiv_2212_12895.unitary_or_antiunitary_of_inducedProjMap_preserves_orth`,
  `Papers.arxiv_2212_12895.unitary_or_antiunitary_of_inducedProjMap_three`,
  `Papers.arxiv_2212_12895.isJointSpectrumPreserving_of_unitary_or_antiunitary`: unitary or
  antiunitary conjugation rigidity of `inducedProjMap α β f` and converse joint-spectrum
  preservation for all tuple lengths.

## Source correspondence

* `Papers.arxiv_2212_12895.preserves_orthogonality_of_isJointSpectrumShrinking_three`,
  `Papers.arxiv_2212_12895.pairwise_orthogonal_of_inducedProjMap_preserves_orth`:
  `\label{lem 3.1}` of `main.tex` (`arXiv:2212.12895v1`).
* `Papers.arxiv_2212_12895.norm_eq_of_inducedProjMap_preserves_orth`,
  `Papers.arxiv_2212_12895.orthonormalBasis_of_inducedProjMap_preserves_orth`: Remark following
  `\label{lem 3.1}` (lines 551–554 of `main.tex`).
* `Papers.arxiv_2212_12895.ringAut_eq_id_or_conj_of_inducedProjMap_preserves_orth`,
  `Papers.arxiv_2212_12895.ringAut_eq_id_or_conj_of_inducedProjMap_shrinking_three`:
  `\label{lem 3.2}`.
* `Papers.arxiv_2212_12895.inducedProjMap_eq_unitaryStarConj`,
  `Papers.arxiv_2212_12895.inducedProjMap_eq_antiunitaryConj`,
  `Papers.arxiv_2212_12895.unitary_or_antiunitary_of_inducedProjMap_three`,
  `Papers.arxiv_2212_12895.isJointSpectrumPreserving_of_unitary_or_antiunitary`: Section 3 part
  of `\label{thm 3.3}` (lines 583–593 of `main.tex`).
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace Papers.arxiv_2212_12895

/-! ### Part 1: Orthogonality preservation under triple joint-spectrum shrinking -/

section OrthogonalityShrinking

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

private lemma isUnit_one_sub_smul_of_isStarProjection {E : H →L[ℂ] H}
    (hE : IsStarProjection E) {t : ℂ} (ht : t ≠ 1) :
    IsUnit (1 - t • E) := by
  rw [ContinuousLinearMap.isUnit_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hsub : x - t • E x = 0 := by simpa [LinearMap.mem_ker] using hx
  have hx_eq : x = t • E x := sub_eq_zero.mp hsub
  have hEx : E x = x := by
    calc
      E x = E (t • E x) := congrArg E hx_eq
      _ = t • (E * E) x := by rw [map_smul]; rfl
      _ = t • E x := by rw [hE.isIdempotentElem.eq]
      _ = x := hx_eq.symm
  have h1t : (1 - t) • x = 0 := by
    rw [sub_smul, one_smul, ← hEx]
    exact hEx.symm ▸ hsub
  exact (smul_eq_zero.mp h1t).resolve_left (sub_ne_zero.mpr ht.symm)

/-- Every surjective map `φ : StarProj H → StarProj H` on a finite-dimensional complex Hilbert
space that shrinks the joint spectrum of any three orthogonal projections preserves orthogonality:
if `P.1 * Q.1 = 0`, then `(φ P).1 * (φ Q).1 = 0`. -/
theorem preserves_orthogonality_of_isJointSpectrumShrinking_three
    {φ : StarProj H → StarProj H} (hsurj : Function.Surjective φ)
    (hφ : IsJointSpectrumShrinking 3 φ) {P Q : StarProj H} (hPQ : P.1 * Q.1 = 0) :
    (φ P).1 * (φ Q).1 = 0 := by
  have hφ2 : IsJointSpectrumShrinking 2 φ := hφ.mono (by omega)
  have hle_compl : P ≤ projCompl Q :=
    starProj_le_iff.mpr ((P.2.mul_eq_zero_iff_le_one_sub Q.2).mp hPQ)
  have hφ_le : φ P ≤ φ (projCompl Q) :=
    (map_le_map_iff_of_isJointSpectrumShrinking hsurj hφ2 P (projCompl Q)).mpr hle_compl
  suffices hcompl_orth : (φ (projCompl Q)).1 * (φ Q).1 = 0 by
    have hle' : (φ (projCompl Q)).1 ≤ 1 - (φ Q).1 :=
      ((φ (projCompl Q)).2.mul_eq_zero_iff_le_one_sub (φ Q).2).mp hcompl_orth
    exact ((φ P).2.mul_eq_zero_iff_le_one_sub (φ Q).2).mpr
      (le_trans (starProj_le_iff.mp hφ_le) hle')
  set P' : StarProj H := projCompl Q
  by_contra hne
  have hne' : (φ Q).1 * (φ P').1 ≠ 0 := fun h0 ↦
    hne (((φ P').2.mul_eq_zero_iff_comm (φ Q).2).mpr h0)
  have hex : ∃ η : H, (φ Q).1 ((φ P').1 η) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne' (ContinuousLinearMap.ext hall)
  obtain ⟨η, hη⟩ := hex
  set u : H := (φ P').1 η
  have hu_ne : u ≠ 0 := fun hu0 ↦ hη (by rw [hu0, map_zero])
  have hunorm_ne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu_ne)
  set ξ : H := (‖u‖ : ℂ)⁻¹ • u
  have hP'u : (φ P').1 u = u := by
    change ((φ P').1 * (φ P').1) η = (φ P').1 η
    rw [(φ P').2.isIdempotentElem.eq]
  have hP'ξ : (φ P').1 ξ = ξ := by
    rw [map_smul, hP'u]
  have hξ_norm : ‖ξ‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hξ_norm
    norm_num at hξ_norm
  have hQξ_ne : (φ Q).1 ξ ≠ 0 := by
    rw [map_smul]
    exact smul_ne_zero (inv_ne_zero hunorm_ne) hη
  set c : ℝ := ‖(φ Q).1 ξ‖
  have hc_pos : 0 < c := norm_pos_iff.mpr hQξ_ne
  have hξξ : ⟪ξ, ξ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hξ_norm]
    simp
  have hQξ_ξ : ⟪(φ Q).1 ξ, ξ⟫_ℂ = (c : ℂ) ^ 2 := (φ Q).2.inner_apply_self ξ
  have hξ_Qξ : ⟪ξ, (φ Q).1 ξ⟫_ℂ = (c : ℂ) ^ 2 := by
    rw [← inner_conj_symm, hQξ_ξ, map_pow, Complex.conj_ofReal]
  have hQξ_Qξ : ⟪(φ Q).1 ξ, (φ Q).1 ξ⟫_ℂ = (c : ℂ) ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    rfl
  set w : H := ξ + (φ Q).1 ξ
  have hw_ξ : ⟪w, ξ⟫_ℂ = 1 + (c : ℂ) ^ 2 := by
    rw [inner_add_left, hξξ, hQξ_ξ]
  have hw_norm_sq : ((‖w‖ : ℂ) ^ 2) = 1 + 3 * (c : ℂ) ^ 2 := by
    have hww : ⟪w, w⟫_ℂ = ((‖w‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K w
    rw [← hww]
    simp only [w, inner_add_left, inner_add_right, hξξ, hξ_Qξ, hQξ_ξ, hQξ_Qξ]
    ring
  have h1c_pos : (0 : ℝ) < 1 + c ^ 2 := by positivity
  have h13c_pos : (0 : ℝ) < 1 + 3 * c ^ 2 := by positivity
  have h1c_ne : (1 : ℂ) + (c : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast h1c_pos.ne'
  have h13c_ne : (1 : ℂ) + 3 * (c : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast h13c_pos.ne'
  set R : StarProj H := rankOneStarProj w
  have hRξ : R.1 ξ = ((1 + (c : ℂ) ^ 2) / (1 + 3 * (c : ℂ) ^ 2)) • w := by
    rw [val_rankOneStarProj, ContinuousLinearMap.spanSingletonProj_apply, hw_ξ, hw_norm_sq]
  set t : ℂ := (1 + 3 * (c : ℂ) ^ 2) / (1 + (c : ℂ) ^ 2)
  have htRξ : t • R.1 ξ = w := by
    rw [hRξ, smul_smul]
    have hmul : t * ((1 + (c : ℂ) ^ 2) / (1 + 3 * (c : ℂ) ^ 2)) = 1 := by
      dsimp only [t]
      field_simp [h1c_ne, h13c_ne]
    rw [hmul, one_smul]
  set R₀ : StarProj H := (shrinkingEquiv hsurj hφ2).symm R
  have hφR₀ : φ R₀ = R := apply_shrinkingEquiv_symm hsurj hφ2 R
  let T : Fin 3 → StarProj H := ![P', Q, R₀]
  let d : Fin 3 → ℂ := ![1, 1, -t]
  have hsum_img : ∑ i : Fin 3, d i • (φ (T i)).1 = (φ P').1 + (φ Q).1 - t • R.1 := by
    rw [Fin.sum_univ_three]
    change (1 : ℂ) • (φ P').1 + (1 : ℂ) • (φ Q).1 + (-t) • (φ R₀).1 = _
    rw [hφR₀, one_smul, one_smul, neg_smul, ← sub_eq_add_neg]
  have hsum_src : ∑ i : Fin 3, d i • (T i).1 = 1 - t • R₀.1 := by
    rw [Fin.sum_univ_three]
    change (1 : ℂ) • P'.1 + (1 : ℂ) • Q.1 + (-t) • R₀.1 = _
    rw [val_projCompl, one_smul, one_smul, neg_smul, sub_add_cancel, ← sub_eq_add_neg]
  have hd_mem : d ∈ Algebra.jointSpectrum ℂ (fun i ↦ (φ (T i)).1) := by
    rw [Algebra.mem_jointSpectrum_iff, hsum_img, ContinuousLinearMap.isUnit_iff_ker_eq_bot]
    intro hker
    have hmem : ξ ∈ LinearMap.ker (((φ P').1 + (φ Q).1 - t • R.1).toLinearMap) := by
      change ((φ P').1 + (φ Q).1 - t • R.1) ξ = 0
      rw [sub_apply, add_apply, smul_apply, hP'ξ, htRξ]
      exact sub_self w
    rw [hker, Submodule.mem_bot] at hmem
    exact hξ_ne hmem
  have hd_mem' := hφ T hd_mem
  rw [Algebra.mem_jointSpectrum_iff, hsum_src] at hd_mem'
  have ht_ne_one : t ≠ 1 := by
    intro ht1
    have hEq : (1 : ℂ) + 3 * (c : ℂ) ^ 2 = 1 + (c : ℂ) ^ 2 :=
      (div_eq_one_iff_eq h1c_ne).mp ht1
    have hc0 : (c : ℂ) = 0 := by
      have h2 : (2 : ℂ) * (c : ℂ) ^ 2 = 0 := by linear_combination hEq
      rcases mul_eq_zero.mp h2 with h20 | hsq
      · norm_num at h20
      · exact sq_eq_zero_iff.mp hsq
    exact hc_pos.ne' (Complex.ofReal_eq_zero.mp hc0)
  exact hd_mem' (isUnit_one_sub_smul_of_isStarProjection R₀.2 ht_ne_one)

/-- Every surjective map `φ : StarProj H → StarProj H` on a finite-dimensional complex Hilbert
space that shrinks the joint spectrum of any three orthogonal projections commutes with
orthocomplementation: `φ (projCompl P) = projCompl (φ P)`. -/
theorem map_projCompl_of_isJointSpectrumShrinking_three
    {φ : StarProj H → StarProj H} (hsurj : Function.Surjective φ)
    (hφ : IsJointSpectrumShrinking 3 φ) (P : StarProj H) :
    φ (projCompl P) = projCompl (φ P) := by
  have hφ2 : IsJointSpectrumShrinking 2 φ := hφ.mono (by omega)
  have horth_src : P.1 * (projCompl P).1 = 0 := by
    rw [val_projCompl, mul_sub, mul_one, P.2.isIdempotentElem.eq, sub_self]
  have horth_img : (φ P).1 * (φ (projCompl P)).1 = 0 :=
    preserves_orthogonality_of_isJointSpectrumShrinking_three hsurj hφ horth_src
  obtain ⟨hjoin, _⟩ := projJoinS_and_projMeetS_map_of_isJointSpectrumShrinking hφ2
    (projJoinS_and_projMeetS_projCompl P).1 (projJoinS_and_projMeetS_projCompl P).2
  have hsum : (φ P).1 + (φ (projCompl P)).1 = 1 := by
    rw [← (φ P).2.projJoin_eq_add_of_mul_eq_zero (φ (projCompl P)).2 horth_img,
      ← val_projJoinS, hjoin, val_one_starProj]
  exact starProj_ext (eq_sub_iff_add_eq'.mpr hsum)

/-- Every surjective map `φ : StarProj H → StarProj H` on a finite-dimensional complex Hilbert
space that shrinks the joint spectrum of any three orthogonal projections preserves and reflects
orthogonality: `(φ P).1 * (φ Q).1 = 0 ↔ P.1 * Q.1 = 0`. -/
theorem mul_map_eq_zero_iff_of_isJointSpectrumShrinking_three
    {φ : StarProj H → StarProj H} (hsurj : Function.Surjective φ)
    (hφ : IsJointSpectrumShrinking 3 φ) (P Q : StarProj H) :
    (φ P).1 * (φ Q).1 = 0 ↔ P.1 * Q.1 = 0 := by
  refine ⟨fun h ↦ ?_, preserves_orthogonality_of_isJointSpectrumShrinking_three hsurj hφ⟩
  have hφ2 : IsJointSpectrumShrinking 2 φ := hφ.mono (by omega)
  have hle : φ P ≤ projCompl (φ Q) :=
    starProj_le_iff.mpr (((φ P).2.mul_eq_zero_iff_le_one_sub (φ Q).2).mp h)
  rw [← map_projCompl_of_isJointSpectrumShrinking_three hsurj hφ Q,
    map_le_map_iff_of_isJointSpectrumShrinking hsurj hφ2] at hle
  exact (P.2.mul_eq_zero_iff_le_one_sub Q.2).mpr (starProj_le_iff.mp hle)

/-- Two rank-one projections `rankOneStarProj u` and `rankOneStarProj v` satisfy
`(rankOneStarProj u).1 * (rankOneStarProj v).1 = 0` iff `⟪u, v⟫_ℂ = 0`. -/
theorem rankOneStarProj_mul_eq_zero_iff {u v : H} :
    (rankOneStarProj u).1 * (rankOneStarProj v).1 = 0 ↔ ⟪u, v⟫_ℂ = 0 := by
  rw [(rankOneStarProj u).2.mul_eq_zero_iff_projRange_le_orthogonal (rankOneStarProj v).2,
    val_rankOneStarProj, val_rankOneStarProj, ContinuousLinearMap.projRange_spanSingletonProj,
    ContinuousLinearMap.projRange_spanSingletonProj, Submodule.span_singleton_le_iff_mem,
    Submodule.mem_orthogonal_singleton_iff_inner_right, inner_eq_zero_symm]

end OrthogonalityShrinking

/-! ### Part 2: Orthogonality and normalization of the target basis `β` -/

section TargetBasisNormalization

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] [Fintype ι]

private lemma inner_semilinearBasisEquiv_eq_zero_of_rankOne_orth
    {α : OrthonormalBasis ι ℂ H} {β : Module.Basis ι ℂ H} {f : ℂ ≃+* ℂ}
    (horth : ∀ P Q : GrassmannProj H 1, P.1.1 * Q.1.1 = 0 →
      (inducedRankOneProjMap α β f P).1.1 * (inducedRankOneProjMap α β f Q).1.1 = 0)
    {u v : H} (huv : ⟪u, v⟫_ℂ = 0) :
    ⟪semilinearBasisEquiv α β f u, semilinearBasisEquiv α β f v⟫_ℂ = 0 := by
  by_cases hu : u = 0
  · simp [hu]
  · by_cases hv : v = 0
    · simp [hv]
    · let P : GrassmannProj H 1 := rankOneGrassmannProj u hu
      let Q : GrassmannProj H 1 := rankOneGrassmannProj v hv
      have hPQ : P.1.1 * Q.1.1 = 0 := by
        simpa only [P, Q, val_rankOneGrassmannProj, rankOneStarProj_mul_eq_zero_iff] using huv
      have himg := horth P Q hPQ
      simpa only [P, Q, val_inducedRankOneProjMap, val_rankOneGrassmannProj,
        inducedProjMap_rankOneStarProj, rankOneStarProj_mul_eq_zero_iff] using himg

/-- If `inducedRankOneProjMap α β f` preserves orthogonality on rank-one projections, then the
vectors of `β` are pairwise orthogonal. -/
theorem pairwise_orthogonal_of_inducedRankOneProjMap_preserves_orth
    {α : OrthonormalBasis ι ℂ H} {β : Module.Basis ι ℂ H} {f : ℂ ≃+* ℂ}
    (horth : ∀ P Q : GrassmannProj H 1, P.1.1 * Q.1.1 = 0 →
      (inducedRankOneProjMap α β f P).1.1 * (inducedRankOneProjMap α β f Q).1.1 = 0) :
    ∀ i j : ι, i ≠ j → ⟪β i, β j⟫_ℂ = 0 := by
  intro i j hij
  have h := inner_semilinearBasisEquiv_eq_zero_of_rankOne_orth horth (α.inner_eq_zero hij)
  simpa only [semilinearBasisEquiv_apply_basis] using h

/-- If `inducedProjMap α β f` preserves orthogonality on `StarProj H`, then the vectors of `β` are
pairwise orthogonal. -/
theorem pairwise_orthogonal_of_inducedProjMap_preserves_orth
    {α : OrthonormalBasis ι ℂ H} {β : Module.Basis ι ℂ H} {f : ℂ ≃+* ℂ}
    (horth : ∀ P Q : StarProj H, P.1 * Q.1 = 0 →
      (inducedProjMap α β f P).1 * (inducedProjMap α β f Q).1 = 0) :
    ∀ i j : ι, i ≠ j → ⟪β i, β j⟫_ℂ = 0 :=
  pairwise_orthogonal_of_inducedRankOneProjMap_preserves_orth
    (fun P Q hPQ ↦ horth P.1 Q.1 hPQ)

/-- If `inducedRankOneProjMap α β f` preserves orthogonality on rank-one projections, then all
basis vectors of `β` have equal norm: `‖β i‖ = ‖β j‖` for all `i, j : ι`. -/
theorem norm_eq_of_inducedRankOneProjMap_preserves_orth
    {α : OrthonormalBasis ι ℂ H} {β : Module.Basis ι ℂ H} {f : ℂ ≃+* ℂ}
    (horth : ∀ P Q : GrassmannProj H 1, P.1.1 * Q.1.1 = 0 →
      (inducedRankOneProjMap α β f P).1.1 * (inducedRankOneProjMap α β f Q).1.1 = 0)
    (i j : ι) :
    ‖β i‖ = ‖β j‖ := by
  by_cases hij : i = j
  · rw [hij]
  · have hβ_orth := pairwise_orthogonal_of_inducedRankOneProjMap_preserves_orth horth
    have hα_pm : ⟪α i + α j, α i - α j⟫_ℂ = 0 := by
      simp only [inner_add_left, inner_sub_right, α.inner_eq_one, α.inner_eq_zero hij,
        α.inner_eq_zero (Ne.symm hij)]
      ring
    have hβ_pm := inner_semilinearBasisEquiv_eq_zero_of_rankOne_orth horth hα_pm
    rw [map_add, map_sub, semilinearBasisEquiv_apply_basis,
      semilinearBasisEquiv_apply_basis] at hβ_pm
    simp only [inner_add_left, inner_sub_right, hβ_orth i j hij, hβ_orth j i (Ne.symm hij),
      inner_self_eq_norm_sq_to_K] at hβ_pm
    have hsqC : ((‖β i‖ : ℂ) ^ 2) = ((‖β j‖ : ℂ) ^ 2) := by linear_combination hβ_pm
    have hsqR : ‖β i‖ ^ 2 = ‖β j‖ ^ 2 := by exact_mod_cast hsqC
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsqR

/-- If `inducedProjMap α β f` preserves orthogonality on `StarProj H`, then all basis vectors of
`β` have equal norm: `‖β i‖ = ‖β j‖` for all `i, j : ι`. -/
theorem norm_eq_of_inducedProjMap_preserves_orth
    {α : OrthonormalBasis ι ℂ H} {β : Module.Basis ι ℂ H} {f : ℂ ≃+* ℂ}
    (horth : ∀ P Q : StarProj H, P.1 * Q.1 = 0 →
      (inducedProjMap α β f P).1 * (inducedProjMap α β f Q).1 = 0)
    (i j : ι) :
    ‖β i‖ = ‖β j‖ :=
  norm_eq_of_inducedRankOneProjMap_preserves_orth (fun P Q hPQ ↦ horth P.1 Q.1 hPQ) i j

/-- If `inducedRankOneProjMap α β f` preserves orthogonality on rank-one projections, rescaling `β`
produces an orthonormal basis `β' : OrthonormalBasis ι ℂ H` with the same induced projection map
`inducedProjMap α β'.toBasis f = inducedProjMap α β f`. -/
theorem orthonormalBasis_of_inducedRankOneProjMap_preserves_orth
    {α : OrthonormalBasis ι ℂ H} {β : Module.Basis ι ℂ H} {f : ℂ ≃+* ℂ}
    (horth : ∀ P Q : GrassmannProj H 1, P.1.1 * Q.1.1 = 0 →
      (inducedRankOneProjMap α β f P).1.1 * (inducedRankOneProjMap α β f Q).1.1 = 0) :
    ∃ β' : OrthonormalBasis ι ℂ H, inducedProjMap α β'.toBasis f = inducedProjMap α β f := by
  rcases isEmpty_or_nonempty ι with hempty | hne
  · have hsub : Subsingleton H := by
      refine ⟨fun x y ↦ ?_⟩
      rw [← α.sum_repr x, ← α.sum_repr y]
      simp
    exact ⟨α, funext fun P ↦ starProj_ext (Subsingleton.elim _ _)⟩
  · obtain ⟨i₀⟩ := hne
    have hβ_orth := pairwise_orthogonal_of_inducedRankOneProjMap_preserves_orth horth
    have hβ_norm := norm_eq_of_inducedRankOneProjMap_preserves_orth horth
    set r : ℝ := ‖β i₀‖
    have hr_ne : r ≠ 0 := norm_ne_zero_iff.mpr (β.ne_zero i₀)
    have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
    let v : ι → H := fun i ↦ (r : ℂ)⁻¹ • β i
    have hon : Orthonormal ℂ v := by
      refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
      · dsimp only [v]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          hβ_norm i i₀, inv_mul_cancel₀ hr_ne]
      · dsimp only [v]
        rw [inner_smul_left, inner_smul_right, hβ_orth i j hij, mul_zero, mul_zero]
    have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
      rw [← β.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe]
      have hmem : v i ∈ Submodule.span ℂ (Set.range v) := Submodule.subset_span ⟨i, rfl⟩
      simpa only [v, smul_inv_smul₀ hrc_ne] using Submodule.smul_mem _ (r : ℂ) hmem
    let β' : OrthonormalBasis ι ℂ H := OrthonormalBasis.mk hon hsp
    have hβ'_apply : ∀ i : ι, β'.toBasis i = (r : ℂ)⁻¹ • β i := by
      intro i
      rw [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_mk]
    have hsemi : ∀ x : H,
        semilinearBasisEquiv α β'.toBasis f x =
          (r : ℂ)⁻¹ • semilinearBasisEquiv α β f x := by
      intro x
      conv_lhs => rw [← α.sum_repr x]
      conv_rhs => rw [← α.sum_repr x]
      rw [semilinearBasisEquiv_sum, semilinearBasisEquiv_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hβ'_apply i, smul_comm]
    refine ⟨β', funext fun P ↦ ?_⟩
    rw [starProj_ext_projRange, projRange_inducedProjMap, projRange_inducedProjMap]
    ext y
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, hsemi]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨f.symm (r : ℂ)⁻¹ • z, P.1.projRange.smul_mem _ hz, ?_⟩
      rw [LinearEquiv.map_smulₛₗ, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨f.symm (r : ℂ) • z, P.1.projRange.smul_mem _ hz, ?_⟩
      rw [LinearEquiv.map_smulₛₗ, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply,
        inv_smul_smul₀ hrc_ne]

/-- If `inducedProjMap α β f` preserves orthogonality on `StarProj H`, rescaling `β` produces an
orthonormal basis `β' : OrthonormalBasis ι ℂ H` with the same induced projection map
`inducedProjMap α β'.toBasis f = inducedProjMap α β f`. -/
theorem orthonormalBasis_of_inducedProjMap_preserves_orth
    {α : OrthonormalBasis ι ℂ H} {β : Module.Basis ι ℂ H} {f : ℂ ≃+* ℂ}
    (horth : ∀ P Q : StarProj H, P.1 * Q.1 = 0 →
      (inducedProjMap α β f P).1 * (inducedProjMap α β f Q).1 = 0) :
    ∃ β' : OrthonormalBasis ι ℂ H, inducedProjMap α β'.toBasis f = inducedProjMap α β f :=
  orthonormalBasis_of_inducedRankOneProjMap_preserves_orth (fun P Q hPQ ↦ horth P.1 Q.1 hPQ)

/-! ### Part 3: Rigidity of the ring automorphism `f : ℂ ≃+* ℂ` -/

/-- When `2 ≤ Module.finrank ℂ H`, `α` is an orthonormal basis, `β` is a basis, and
`inducedRankOneProjMap α β f` preserves orthogonality of rank-one projections, the ring
automorphism `f : ℂ ≃+* ℂ` is either the identity or complex conjugation. -/
theorem ringAut_eq_id_or_conj_of_inducedRankOneProjMap_preserves_orth
    (hn : 2 ≤ Module.finrank ℂ H) {α : OrthonormalBasis ι ℂ H}
    {β : Module.Basis ι ℂ H} {f : ℂ ≃+* ℂ}
    (horth : ∀ P Q : GrassmannProj H 1, P.1.1 * Q.1.1 = 0 →
      (inducedRankOneProjMap α β f P).1.1 * (inducedRankOneProjMap α β f Q).1.1 = 0) :
    (∀ z : ℂ, f z = z) ∨ (∀ z : ℂ, f z = star z) := by
  obtain ⟨β', hβ'_eq⟩ := orthonormalBasis_of_inducedRankOneProjMap_preserves_orth horth
  have horth' : ∀ P Q : GrassmannProj H 1, P.1.1 * Q.1.1 = 0 →
      (inducedRankOneProjMap α β'.toBasis f P).1.1 *
        (inducedRankOneProjMap α β'.toBasis f Q).1.1 = 0 := by
    intro P Q hPQ
    simpa only [val_inducedRankOneProjMap, hβ'_eq] using horth P Q hPQ
  have hcard : 2 ≤ Fintype.card ι := by
    rwa [Module.finrank_eq_card_basis α.toBasis] at hn
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i₀, i₁, hij⟩ := exists_pair_ne ι
  have hf_nonneg : ∀ t : ℝ, 0 ≤ t → f (t : ℂ) = (Complex.normSq (f (Real.sqrt t : ℂ)) : ℂ) := by
    intro t ht
    let u : H := (t : ℂ) • α i₀ + (Real.sqrt t : ℂ) • α i₁
    let v : H := α i₀ - (Real.sqrt t : ℂ) • α i₁
    have huv : ⟪u, v⟫_ℂ = 0 := by
      simp only [u, v, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
        α.inner_eq_one, α.inner_eq_zero hij, α.inner_eq_zero hij.symm, Complex.conj_ofReal]
      norm_cast
      simp only [mul_zero, mul_one, zero_add, add_zero, Real.mul_self_sqrt ht, sub_self]
    have himg := inner_semilinearBasisEquiv_eq_zero_of_rankOne_orth horth' huv
    simp only [u, v, map_add, map_sub, LinearEquiv.map_smulₛₗ, RingEquiv.coe_toRingHom,
      semilinearBasisEquiv_apply_basis, OrthonormalBasis.coe_toBasis] at himg
    simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
      β'.inner_eq_one, β'.inner_eq_zero hij, β'.inner_eq_zero hij.symm] at himg
    have hstar_eq : star (f (t : ℂ)) = star (f (Real.sqrt t : ℂ)) * f (Real.sqrt t : ℂ) := by
      change starRingEnd ℂ (f (t : ℂ)) =
        starRingEnd ℂ (f (Real.sqrt t : ℂ)) * f (Real.sqrt t : ℂ)
      linear_combination himg
    have hconj := congrArg star hstar_eq
    rw [star_star, star_mul, star_star, mul_comm, ← starRingEnd_apply,
      Complex.mul_conj] at hconj
    exact hconj
  have hf_im_nonneg : ∀ t : ℝ, 0 ≤ t → (f (t : ℂ)).im = 0 ∧ 0 ≤ (f (t : ℂ)).re := by
    intro t ht
    rw [hf_nonneg t ht, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, Complex.normSq_nonneg _⟩
  have hf_rat : ∀ q : ℚ, f ((q : ℝ) : ℂ) = ((q : ℝ) : ℂ) := by
    intro q
    rw [Complex.ofReal_ratCast, map_ratCast]
  have hf_real : ∀ t : ℝ, f (t : ℂ) = (t : ℂ) := by
    intro t
    have him : (f (t : ℂ)).im = 0 := by
      rcases le_or_gt 0 t with ht | ht
      · exact (hf_im_nonneg t ht).1
      · have hneg : f ((-t : ℝ) : ℂ) = -f (t : ℂ) := by
          rw [Complex.ofReal_neg, map_neg]
        have him' := (hf_im_nonneg (-t) (by linarith)).1
        rw [hneg, Complex.neg_im, neg_eq_zero] at him'
        exact him'
    have hre : (f (t : ℂ)).re = t := by
      refine le_antisymm ?_ ?_
      · by_contra hgt
        push Not at hgt
        obtain ⟨q, hqt, hqf⟩ := exists_rat_btwn hgt
        have hsub : f (((q : ℝ) - t : ℝ) : ℂ) = ((q : ℝ) : ℂ) - f (t : ℂ) := by
          rw [Complex.ofReal_sub, map_sub, hf_rat q]
        have hge := (hf_im_nonneg ((q : ℝ) - t) (by linarith)).2
        rw [hsub, Complex.sub_re, Complex.ofReal_re] at hge
        linarith
      · by_contra hlt
        push Not at hlt
        obtain ⟨q, hqf, hqt⟩ := exists_rat_btwn hlt
        have hsub : f ((t - (q : ℝ) : ℝ) : ℂ) = f (t : ℂ) - ((q : ℝ) : ℂ) := by
          rw [Complex.ofReal_sub, map_sub, hf_rat q]
        have hge := (hf_im_nonneg (t - (q : ℝ)) (by linarith)).2
        rw [hsub, Complex.sub_re, Complex.ofReal_re] at hge
        linarith
    exact Complex.ext hre (him.trans (Complex.ofReal_im t).symm)
  have hfI_sq : f Complex.I ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hfI_sq with hfI | hfI
  · left
    intro z
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, hf_real z.re, hf_real z.im, hfI, Complex.re_add_im]
  · right
    intro z
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, hf_real z.re, hf_real z.im, hfI]
    apply Complex.ext <;> simp

/-- When `2 ≤ Module.finrank ℂ H`, `α` is an orthonormal basis, `β` is a basis, and
`inducedProjMap α β f` preserves orthogonality on `StarProj H`, the ring automorphism
`f : ℂ ≃+* ℂ` is either the identity or complex conjugation. -/
theorem ringAut_eq_id_or_conj_of_inducedProjMap_preserves_orth
    (hn : 2 ≤ Module.finrank ℂ H) {α : OrthonormalBasis ι ℂ H}
    {β : Module.Basis ι ℂ H} {f : ℂ ≃+* ℂ}
    (horth : ∀ P Q : StarProj H, P.1 * Q.1 = 0 →
      (inducedProjMap α β f P).1 * (inducedProjMap α β f Q).1 = 0) :
    (∀ z : ℂ, f z = z) ∨ (∀ z : ℂ, f z = star z) :=
  ringAut_eq_id_or_conj_of_inducedRankOneProjMap_preserves_orth hn
    (fun P Q hPQ ↦ horth P.1 Q.1 hPQ)

/-- When `2 ≤ Module.finrank ℂ H` and `inducedProjMap α β f` shrinks the joint spectrum of every
triple of orthogonal projections, the ring automorphism `f : ℂ ≃+* ℂ` is either the identity or
complex conjugation. -/
theorem ringAut_eq_id_or_conj_of_inducedProjMap_shrinking_three
    (hn : 2 ≤ Module.finrank ℂ H) {α : OrthonormalBasis ι ℂ H}
    {β : Module.Basis ι ℂ H} {f : ℂ ≃+* ℂ}
    (hφ : IsJointSpectrumShrinking 3 (inducedProjMap α β f)) :
    (∀ z : ℂ, f z = z) ∨ (∀ z : ℂ, f z = star z) :=
  ringAut_eq_id_or_conj_of_inducedProjMap_preserves_orth hn
    (fun _ _ hPQ ↦ preserves_orthogonality_of_isJointSpectrumShrinking_three
      (inducedProjMap_bijective α β f).2 hφ hPQ)

end TargetBasisNormalization

/-! ### Part 4: Unitary and antiunitary conjugation rigidity -/

/-- Complex conjugation `starRingEnd ℂ` packaged as a ring automorphism `ℂ ≃+* ℂ`. -/
@[expose] def complexConjRingEquiv : ℂ ≃+* ℂ :=
  { starRingEnd ℂ with
    invFun := starRingEnd ℂ
    left_inv := star_star
    right_inv := star_star }

@[simp] theorem complexConjRingEquiv_apply (z : ℂ) : complexConjRingEquiv z = star z := rfl

section AntiunitaryBasis

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- The antiunitary equivalence `H ≃ₗᵢ⋆[ℂ] H` sending `∑ i, z i • β i` to `∑ i, star (z i) • α i`
for two orthonormal bases `β` and `α` indexed by `ι`. -/
@[expose] noncomputable def basisAntiunitaryEquiv
    (β α : OrthonormalBasis ι ℂ H) : H ≃ₗᵢ⋆[ℂ] H :=
  { semilinearBasisEquiv β α.toBasis complexConjRingEquiv with
    norm_map' := fun x ↦ by
      set e := semilinearBasisEquiv β α.toBasis complexConjRingEquiv
      have hsq : ‖e x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← α.sum_sq_norm_inner_right (e x), ← β.sum_sq_norm_inner_right x]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hc : ⟪α i, e x⟫_ℂ = star ⟪β i, x⟫_ℂ := by
          rw [← α.repr_apply_apply, ← α.coe_toBasis_repr_apply, repr_semilinearBasisEquiv,
            β.coe_toBasis_repr_apply, β.repr_apply_apply]
          rfl
        rw [hc, norm_star]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- `basisAntiunitaryEquiv β α` maps each basis vector `β i` to `α i`. -/
@[simp] theorem basisAntiunitaryEquiv_apply_basis
    (β α : OrthonormalBasis ι ℂ H) (i : ι) :
    basisAntiunitaryEquiv β α (β i) = α i := by
  change semilinearBasisEquiv β α.toBasis complexConjRingEquiv (β i) = α.toBasis i
  exact semilinearBasisEquiv_apply_basis β α.toBasis complexConjRingEquiv i

/-- The inverse of `basisAntiunitaryEquiv β α` agrees with
`semilinearBasisEquiv α β.toBasis complexConjRingEquiv`. -/
@[simp] theorem basisAntiunitaryEquiv_symm_apply
    (β α : OrthonormalBasis ι ℂ H) (x : H) :
    (basisAntiunitaryEquiv β α).symm x =
      semilinearBasisEquiv α β.toBasis complexConjRingEquiv x :=
  rfl

end AntiunitaryBasis

section UnitaryAntiunitaryRealization

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] [Fintype ι]

/-- When `α` and `β` are orthonormal bases and `f : ℂ ≃+* ℂ` is the identity on `ℂ`,
`inducedProjMap α β.toBasis f` equals unitary conjugation `unitaryConjStarProj U` by
`U = β.equiv α (Equiv.refl ι)`. -/
theorem inducedProjMap_eq_unitaryConjStarProj
    (α β : OrthonormalBasis ι ℂ H) {f : ℂ ≃+* ℂ} (hf : ∀ z : ℂ, f z = z) :
    inducedProjMap α β.toBasis f = unitaryConjStarProj (β.equiv α (Equiv.refl ι)) := by
  let U : H ≃ₗᵢ[ℂ] H := β.equiv α (Equiv.refl ι)
  have hUsym : ∀ x : H, U.symm x = semilinearBasisEquiv α β.toBasis f x := by
    intro x
    conv_lhs => rw [← α.sum_repr x]
    conv_rhs => rw [← α.sum_repr x]
    rw [map_sum, semilinearBasisEquiv_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hf (α.repr x i), OrthonormalBasis.coe_toBasis]
    have hbasis : U.symm (α i) = β i := by
      simp [U]
    rw [hbasis]
  ext P : 1
  rw [starProj_ext_projRange, projRange_inducedProjMap, val_unitaryConjStarProj,
    ContinuousLinearMap.projRange_unitaryStarConj]
  ext y
  rw [Submodule.mem_map, Submodule.mem_map]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  change semilinearBasisEquiv α β.toBasis f x = y ↔ U.symm x = y
  rw [hUsym x]

/-- When `α` and `β` are orthonormal bases and `f : ℂ ≃+* ℂ` is the identity on `ℂ`, there exists a
unitary equivalence `U : H ≃ₗᵢ[ℂ] H` such that
`(inducedProjMap α β.toBasis f P).1 = ContinuousLinearMap.unitaryStarConj U P.1` for every
`P : StarProj H`. -/
theorem inducedProjMap_eq_unitaryStarConj
    (α β : OrthonormalBasis ι ℂ H) {f : ℂ ≃+* ℂ} (hf : ∀ z : ℂ, f z = z) :
    ∃ U : H ≃ₗᵢ[ℂ] H, ∀ P : StarProj H,
      (inducedProjMap α β.toBasis f P).1 = ContinuousLinearMap.unitaryStarConj U P.1 :=
  ⟨β.equiv α (Equiv.refl ι), fun P ↦ by
    rw [inducedProjMap_eq_unitaryConjStarProj α β hf, val_unitaryConjStarProj]⟩

/-- When `α` and `β` are orthonormal bases and `f : ℂ ≃+* ℂ` is complex conjugation,
`inducedProjMap α β.toBasis f` equals antiunitary conjugation `antiunitaryConjStarProj U` by
`U = basisAntiunitaryEquiv β α`. -/
theorem inducedProjMap_eq_antiunitaryConjStarProj
    (α β : OrthonormalBasis ι ℂ H) {f : ℂ ≃+* ℂ} (hf : ∀ z : ℂ, f z = star z) :
    inducedProjMap α β.toBasis f = antiunitaryConjStarProj (basisAntiunitaryEquiv β α) := by
  have hf_eq : f = complexConjRingEquiv := RingEquiv.ext hf
  subst hf_eq
  ext P : 1
  rw [starProj_ext_projRange, projRange_inducedProjMap, val_antiunitaryConjStarProj,
    ContinuousLinearMap.projRange_antiunitaryConj]
  ext y
  rw [Submodule.mem_map, Submodule.mem_map]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ Iff.rfl

/-- When `α` and `β` are orthonormal bases and `f : ℂ ≃+* ℂ` is complex conjugation, there exists
an antiunitary equivalence `U : H ≃ₗᵢ⋆[ℂ] H` such that
`(inducedProjMap α β.toBasis f P).1 = ContinuousLinearMap.antiunitaryConj U P.1` for every
`P : StarProj H`. -/
theorem inducedProjMap_eq_antiunitaryConj
    (α β : OrthonormalBasis ι ℂ H) {f : ℂ ≃+* ℂ} (hf : ∀ z : ℂ, f z = star z) :
    ∃ U : H ≃ₗᵢ⋆[ℂ] H, ∀ P : StarProj H,
      (inducedProjMap α β.toBasis f P).1 = ContinuousLinearMap.antiunitaryConj U P.1 :=
  ⟨basisAntiunitaryEquiv β α, fun P ↦ by
    rw [inducedProjMap_eq_antiunitaryConjStarProj α β hf, val_antiunitaryConjStarProj]⟩

/-- If `2 ≤ Module.finrank ℂ H` and `inducedRankOneProjMap α β f` preserves orthogonality of
rank-one projections, then `inducedProjMap α β f` is given by unitary conjugation
`unitaryConjStarProj U` or antiunitary conjugation `antiunitaryConjStarProj U`. -/
theorem unitary_or_antiunitary_of_inducedRankOneProjMap_preserves_orth
    (hn : 2 ≤ Module.finrank ℂ H) {α : OrthonormalBasis ι ℂ H}
    {β : Module.Basis ι ℂ H} {f : ℂ ≃+* ℂ}
    (horth : ∀ P Q : GrassmannProj H 1, P.1.1 * Q.1.1 = 0 →
      (inducedRankOneProjMap α β f P).1.1 * (inducedRankOneProjMap α β f Q).1.1 = 0) :
    (∃ U : H ≃ₗᵢ[ℂ] H, inducedProjMap α β f = unitaryConjStarProj U) ∨
      (∃ U : H ≃ₗᵢ⋆[ℂ] H, inducedProjMap α β f = antiunitaryConjStarProj U) := by
  obtain ⟨β', hβ'_eq⟩ := orthonormalBasis_of_inducedRankOneProjMap_preserves_orth horth
  rcases ringAut_eq_id_or_conj_of_inducedRankOneProjMap_preserves_orth hn horth with hf | hf
  · left
    exact ⟨β'.equiv α (Equiv.refl ι),
      hβ'_eq.symm.trans (inducedProjMap_eq_unitaryConjStarProj α β' hf)⟩
  · right
    exact ⟨basisAntiunitaryEquiv β' α,
      hβ'_eq.symm.trans (inducedProjMap_eq_antiunitaryConjStarProj α β' hf)⟩

/-- If `2 ≤ Module.finrank ℂ H` and `inducedProjMap α β f` preserves orthogonality on `StarProj H`,
then `inducedProjMap α β f` is given pointwise by `ContinuousLinearMap.unitaryStarConj U` for some
unitary `U : H ≃ₗᵢ[ℂ] H` or by `ContinuousLinearMap.antiunitaryConj U` for some antiunitary
`U : H ≃ₗᵢ⋆[ℂ] H`. -/
theorem unitary_or_antiunitary_of_inducedProjMap_preserves_orth
    (hn : 2 ≤ Module.finrank ℂ H) {α : OrthonormalBasis ι ℂ H}
    {β : Module.Basis ι ℂ H} {f : ℂ ≃+* ℂ}
    (horth : ∀ P Q : StarProj H, P.1 * Q.1 = 0 →
      (inducedProjMap α β f P).1 * (inducedProjMap α β f Q).1 = 0) :
    (∃ U : H ≃ₗᵢ[ℂ] H, ∀ P : StarProj H,
        (inducedProjMap α β f P).1 = ContinuousLinearMap.unitaryStarConj U P.1) ∨
      (∃ U : H ≃ₗᵢ⋆[ℂ] H, ∀ P : StarProj H,
        (inducedProjMap α β f P).1 = ContinuousLinearMap.antiunitaryConj U P.1) := by
  rcases unitary_or_antiunitary_of_inducedRankOneProjMap_preserves_orth hn
      (fun P Q hPQ ↦ horth P.1 Q.1 hPQ) with ⟨U, hU⟩ | ⟨U, hU⟩
  · exact Or.inl ⟨U, fun P ↦ by rw [hU, val_unitaryConjStarProj]⟩
  · exact Or.inr ⟨U, fun P ↦ by rw [hU, val_antiunitaryConjStarProj]⟩

/-- If `2 ≤ Module.finrank ℂ H`, `φ = inducedProjMap α β f`, and `φ` shrinks the joint spectrum of
every triple of orthogonal projections, then `φ` is implemented by unitary conjugation
`P ↦ U^* P U` or antiunitary conjugation `P ↦ U^* P U`. -/
theorem unitary_or_antiunitary_of_inducedProjMap_three
    (hn : 2 ≤ Module.finrank ℂ H) {α : OrthonormalBasis ι ℂ H}
    {β : Module.Basis ι ℂ H} {f : ℂ ≃+* ℂ} {φ : StarProj H → StarProj H}
    (hφ_eq : φ = inducedProjMap α β f) (hφ : IsJointSpectrumShrinking 3 φ) :
    (∃ U : H ≃ₗᵢ[ℂ] H, ∀ P : StarProj H, (φ P).1 = ContinuousLinearMap.unitaryStarConj U P.1) ∨
      (∃ U : H ≃ₗᵢ⋆[ℂ] H, ∀ P : StarProj H,
        (φ P).1 = ContinuousLinearMap.antiunitaryConj U P.1) := by
  subst hφ_eq
  exact unitary_or_antiunitary_of_inducedProjMap_preserves_orth hn
    (fun _ _ hPQ ↦ preserves_orthogonality_of_isJointSpectrumShrinking_three
      (inducedProjMap_bijective α β f).2 hφ hPQ)

end UnitaryAntiunitaryRealization

section ConversePreservation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Any map `φ : StarProj H → StarProj H` implemented by unitary conjugation or antiunitary
conjugation preserves the joint spectrum of every `k`-tuple of orthogonal projections for all
`k : ℕ`. -/
theorem isJointSpectrumPreserving_of_unitary_or_antiunitary
    {φ : StarProj H → StarProj H}
    (hU : (∃ U : H ≃ₗᵢ[ℂ] H,
        ∀ P : StarProj H, (φ P).1 = ContinuousLinearMap.unitaryStarConj U P.1) ∨
      (∃ U : H ≃ₗᵢ⋆[ℂ] H,
        ∀ P : StarProj H, (φ P).1 = ContinuousLinearMap.antiunitaryConj U P.1))
    (k : ℕ) :
    IsJointSpectrumPreserving k φ := by
  rcases hU with ⟨U, hU⟩ | ⟨U, hU⟩
  · have hEq : φ = unitaryConjStarProj U := funext fun P ↦ starProj_ext (hU P)
    rw [hEq]
    exact isJointSpectrumPreserving_unitaryConjStarProj k U
  · have hEq : φ = antiunitaryConjStarProj U := funext fun P ↦ starProj_ext (hU P)
    rw [hEq]
    exact isJointSpectrumPreserving_antiunitaryConjStarProj k U

end ConversePreservation

end Papers.arxiv_2212_12895
