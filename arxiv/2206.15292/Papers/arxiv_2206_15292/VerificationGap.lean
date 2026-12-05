module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huangjun Zhu, Yunting Li, Tianyi Chen,
   "Efficient Verification of Ground States of Frustration-Free Hamiltonians", arXiv:2206.15292
   (v1), https://arxiv.org/abs/2206.15292, DOI: https://doi.org/10.22331/q-2024-01-10-1221.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_15292.DetectabilityLemma

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Local Bond and Matching Verification Operators and Spectral-Gap Reduction

This module formalizes the operator-order preliminaries and Section 4.1 of
Zhu, Li, and Chen (`arXiv:2206.15292v1`) under standard Lean axioms: positive-operator product
bounds and the operator AM-GM inequality for commuting positive operators, local bond verification
protocols, matching test and verification operators, and the reduction of the uniform matching
verification spectral gap to the ideal matching protocol (`\nu(\Omega(\mathcal{M})) \ge
\nu_E \nu(\Omega_0(\mathcal{M}))`).

## Main declarations

- `nonUnitSingularBound_pos_of_not_commute`,
  `maxPairwiseNonUnitSingular_pos_of_nonCommuteIndex_pos`, `spectralGap_le_card`,
  `exists_unit_eigenvector_spectralGap`: strict positivity of `s` for non-commuting projectors and
  spectral-gap eigenstate properties.
- `loewnerLE_zero_mul_of_commute`, `loewnerLE_prodListOp`, `loewnerLE_prod_le_avg_of_commute`:
  positivity, product monotonicity, and operator AM-GM inequality for commuting positive bounded
  operators on finite-dimensional complex Hilbert spaces.
- `IsLocalBondProtocol`, `maxBondBeta`, `minBondSpectralGap`, `matchingTestOp`,
  `idealMatchingProj`, `matchingVerificationOp`, `uniformMatchingVerificationOp`,
  `idealMatchingVerificationOp`, `uniformMatchingVerificationOp_spectralGap_ge`,
  `matchingTestOp_apply_eq_self_iff`: bond and matching verification operators, reduction to the
  ideal matching spectral gap, and unit-pass kernel characterization.

## Source correspondence

- `\label{sec:EVGS}`,
  `\label{eq:nunup}` (`EVGS.tex`): `IsLocalBondProtocol`,
  `maxBondBeta`, `minBondSpectralGap`, `matchingTestOp`, `matchingTestOp_apply_eq_self_iff`,
  `idealMatchingProj`, `matchingVerificationOp`, `uniformMatchingVerificationOp`,
  `idealMatchingVerificationOp`, `uniformMatchingVerificationOp_loewnerLE_ideal`,
  `uniformMatchingVerificationOp_spectralGap_ge`.

## Formalization Notes

None.
-/

public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2206_15292

section SpectralPreliminaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- Two non-commuting orthogonal projectors on a finite-dimensional complex Hilbert space have
strictly positive `nonUnitSingularBound`. -/
theorem nonUnitSingularBound_pos_of_not_commute {P Q : H →L[ℂ] H}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q) (hnc : P * Q ≠ Q * P) :
    0 < nonUnitSingularBound P Q := by
  refine lt_of_le_of_ne (nonUnitSingularBound_nonneg P Q) fun h0 ↦ hnc ?_
  let U := LinearMap.range P.toLinearMap ⊓ LinearMap.range Q.toLinearMap
  have hnorm : ‖P * Q - U.starProjection‖ = 0 := by
    rw [← nonUnitSingularBound_def]
    exact h0.symm
  have heq : P * Q = U.starProjection := sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  have hstar : star (P * Q) = Q * P := by
    rw [star_mul, hP.1.star_eq, hQ.1.star_eq]
  calc
    P * Q = U.starProjection := heq
    _ = star U.starProjection := (isSelfAdjoint_starProjection U).star_eq.symm
    _ = star (P * Q) := by rw [heq]
    _ = Q * P := hstar

/-- Whenever a frustration-free Hamiltonian has `1 ≤ ham.nonCommuteIndex`, its pairwise non-unit
singular value bound `maxPairwiseNonUnitSingular ham.proj` is strictly positive. -/
theorem maxPairwiseNonUnitSingular_pos_of_nonCommuteIndex_pos {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) (hg : 1 ≤ ham.nonCommuteIndex) :
    0 < maxPairwiseNonUnitSingular ham.proj := by
  classical
  have hex : ∃ k j : ι, j ≠ k ∧ ham.proj j * ham.proj k ≠ ham.proj k * ham.proj j := by
    by_contra hall
    push Not at hall
    have hg0 : ham.nonCommuteIndex ≤ 0 := by
      change (Finset.univ.sup fun k : ι ↦
        #{j ∈ (Finset.univ : Finset ι) |
          j ≠ k ∧ ham.proj j * ham.proj k ≠ ham.proj k * ham.proj j}) ≤ 0
      refine Finset.sup_le fun k _ ↦ ?_
      have hempty : ({j ∈ (Finset.univ : Finset ι) |
          j ≠ k ∧ ham.proj j * ham.proj k ≠ ham.proj k * ham.proj j}) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and, Classical.not_not]
        exact hall k j
      simp [hempty]
    omega
  rcases hex with ⟨k, j, hjk, hnc⟩
  exact (nonUnitSingularBound_pos_of_not_commute (ham.isOrthProj_proj j) (ham.isOrthProj_proj k)
    hnc).trans_le (nonUnitSingularBound_le_maxPairwiseNonUnitSingular ham.proj hjk)

/-- When `ham.groundProjector ≠ 1`, the spectral gap of `ham` is at most the number of projector
terms `Fintype.card ι`. -/
theorem spectralGap_le_card {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) (hne : ham.groundProjector ≠ 1) :
    ham.spectralGap ≤ (Fintype.card ι : ℝ) := by
  have h1Q : 1 - ham.groundProjector ≠ 0 := sub_ne_zero.mpr hne.symm
  obtain ⟨x, hx⟩ : ∃ x : H, (1 - ham.groundProjector) x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h1Q (ContinuousLinearMap.ext hall)
  let y := (1 - ham.groundProjector) x
  have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hy_orth : y ∈ ham.groundSpaceᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    change inner ℂ u ((1 - ham.groundSpace.starProjection) x) = 0
    rw [sub_apply, one_apply_eq_self]
    exact Submodule.inner_right_of_mem_orthogonal hu
      (ham.groundSpace.sub_starProjection_mem_orthogonal x)
  have hlo := ham.spectralGap_mul_norm_sq_le hy_orth
  have hhi : Complex.re (inner ℂ y (ham.op y)) ≤ (Fintype.card ι : ℝ) * ‖y‖ ^ 2 := by
    change Complex.re (inner ℂ y ((∑ k : ι, ham.proj k) y)) ≤ _
    simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
    calc
      ∑ k : ι, Complex.re (inner ℂ y (ham.proj k y)) = ∑ k : ι, ‖ham.proj k y‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ ((ham.isOrthProj_proj k).norm_sq_eq_re_inner y).symm
      _ ≤ ∑ _k : ι, ‖y‖ ^ 2 := Finset.sum_le_sum fun k _ ↦
        pow_le_pow_left₀ (norm_nonneg _) ((ham.isOrthProj_proj k).norm_apply_le y) 2
      _ = (Fintype.card ι : ℝ) * ‖y‖ ^ 2 := by simp
  exact le_of_mul_le_mul_right (hlo.trans hhi) hy_pos

/-- When `ham.groundProjector ≠ 1`, there exists a unit vector `v ∈ ham.groundSpaceᗮ` that is an
eigenvector of `ham.op` with eigenvalue `ham.spectralGap`. -/
theorem exists_unit_eigenvector_spectralGap {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) (hne : ham.groundProjector ≠ 1) :
    ∃ v : H, ‖v‖ = 1 ∧ v ∈ ham.groundSpaceᗮ ∧ ham.groundProjector v = 0 ∧
      ham.op v = (ham.spectralGap : ℂ) • v := by
  set n := Module.finrank ℂ H
  have hγ_pos : 0 < ham.spectralGap := (spectralGap_pos_iff_groundProjector_ne_one ham).mpr hne
  have hsa : IsSelfAdjoint ham.op := by
    change star ham.op = ham.op
    rw [FrustrationFreeHam.op_def, star_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (ham.isOrthProj_proj k).1.star_eq
  have hsym : (ham.op : H →ₗ[ℂ] H).IsSymmetric := hsa.isSymmetric
  let b := hsym.eigenvectorBasis (rfl : Module.finrank ℂ H = n)
  let lam := hsym.eigenvalues (rfl : Module.finrank ℂ H = n)
  let S := {μ : ℝ | 0 < μ ∧ Module.End.HasEigenvalue ham.op.toLinearMap (μ : ℂ)}
  let F : Finset ℝ := (Finset.univ.filter (fun i : Fin n ↦ 0 < lam i)).image lam
  have hS_eq : S = (F : Set ℝ) := by
    ext μ
    simp only [S, F, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hμ, heig⟩
      obtain ⟨i, hi⟩ := hsym.exists_eigenvalues_eq (rfl : Module.finrank ℂ H = n) heig
      have hiR : lam i = μ := Complex.ofReal_injective hi
      exact ⟨i, hiR.symm ▸ hμ, hiR⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, hsym.hasEigenvalue_eigenvalues (rfl : Module.finrank ℂ H = n) i⟩
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : ham.spectralGap = 0 := by
      change sInf S = 0
      rw [hempty, Real.sInf_empty]
    linarith
  have hF_ne : F.Nonempty := Finset.coe_nonempty.mp (hS_eq ▸ hS_ne)
  have hgap_eq_min : ham.spectralGap = F.min' hF_ne := by
    change sInf S = F.min' hF_ne
    rw [hS_eq]
    apply le_antisymm
    · exact csInf_le ⟨0, fun μ hμ ↦ (hS_eq ▸ Finset.mem_coe.mpr hμ : μ ∈ S).1.le⟩
        (Finset.min'_mem F hF_ne)
    · exact le_csInf (Finset.coe_nonempty.mpr hF_ne) fun μ hμ ↦
        Finset.min'_le F μ (Finset.mem_coe.mp hμ)
  have hmem_gap : ham.spectralGap ∈ S := by
    rw [hS_eq, hgap_eq_min]
    exact Finset.min'_mem F hF_ne
  obtain ⟨i₀, hi₀⟩ := hsym.exists_eigenvalues_eq (rfl : Module.finrank ℂ H = n) hmem_gap.2
  have hv_eig : ham.op (b i₀) = (ham.spectralGap : ℂ) • b i₀ := by
    rw [← hi₀]
    exact hsym.apply_eigenvectorBasis (rfl : Module.finrank ℂ H = n) i₀
  have hv_orth : b i₀ ∈ ham.groundSpaceᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hop_u : ham.op u = 0 := by
      rw [FrustrationFreeHam.op_def]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun k _ ↦ (Submodule.mem_iInf _).mp hu k
    have hsym_in : inner ℂ u (ham.op (b i₀)) = inner ℂ (ham.op u) (b i₀) := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hsa.adjoint_eq]
    rw [hv_eig, hop_u, inner_smul_right, inner_zero_left] at hsym_in
    rcases mul_eq_zero.mp hsym_in with hγ0 | hin0
    · exact absurd (Complex.ofReal_injective hγ0) hγ_pos.ne'
    · exact hin0
  have hv_proj : ham.groundProjector (b i₀) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff ham.groundSpace).mpr hv_orth
  exact ⟨b i₀, b.norm_eq_one i₀, hv_orth, hv_proj, hv_eig⟩

end SpectralPreliminaries

section CommutingPositiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Permutation invariance of `prodListOp` for pairwise-commuting operator families. -/
private lemma prodListOp_perm_of_commute {α : Type*} (f : α → (H →L[ℂ] H))
    {L₁ L₂ : List α} (hp : L₁.Perm L₂)
    (hc : ∀ a ∈ L₁, ∀ b ∈ L₁, a ≠ b → Commute (f a) (f b)) :
    prodListOp (L₁.map f) = prodListOp (L₂.map f) := by
  have hc' : ∀ a ∈ L₁, ∀ b ∈ L₁, Commute (f a) (f b) := fun a ha b hb ↦ by
    by_cases hab : a = b
    · subst hab; exact Commute.refl (f a)
    · exact hc a ha b hb hab
  clear hc
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    rw [List.map_cons, List.map_cons, prodListOp_cons, prodListOp_cons,
      ih fun a ha b hb ↦ hc' a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)]
  | swap x y l =>
    simp only [List.map_cons, prodListOp_cons, ← mul_assoc,
      (hc' y (by simp) x (by simp)).eq]
  | trans p₁ _ ih₁ ih₂ =>
    exact (ih₁ hc').trans
      (ih₂ fun a ha b hb ↦ hc' a (p₁.mem_iff.mpr ha) b (p₁.mem_iff.mpr hb))

section CompleteOrder

variable [CompleteSpace H]

/-- Every subspace test `T` for an orthogonal projector `Q` satisfies `loewnerLE Q T`. -/
theorem loewnerLE_of_isSubspaceTest {Q T : H →L[ℂ] H} (hQ : IsOrthProj Q)
    (hT : IsSubspaceTest Q T) : loewnerLE Q T := by
  intro x
  have hcomp := sub_proj_eq_comp_one_sub hQ hT
  have hadj : (1 - Q).adjoint = 1 - Q := hQ.one_sub.1.adjoint_eq
  have hinner : inner ℂ x ((T - Q) x) = inner ℂ ((1 - Q) x) (T ((1 - Q) x)) := by
    calc
      inner ℂ x ((T - Q) x) = inner ℂ x ((1 - Q) (T ((1 - Q) x))) := by rw [hcomp]; rfl
      _ = inner ℂ x ((1 - Q).adjoint (T ((1 - Q) x))) := by rw [hadj]
      _ = inner ℂ ((1 - Q) x) (T ((1 - Q) x)) :=
        ContinuousLinearMap.adjoint_inner_right (1 - Q) x (T ((1 - Q) x))
  rw [hinner]
  simpa using hT.2.1 ((1 - Q) x)

/-- Rayleigh-quotient upper bound for `subspaceBeta Q Ω`: if `Ω` is a subspace test for an
orthogonal projector `Q` and `Re ⟨x, (Ω - Q) x⟩ ≤ C ‖x‖²` for all `x` (`0 ≤ C`), then
`subspaceBeta Q Ω ≤ C` and `1 - C ≤ subspaceSpectralGap Q Ω`. -/
theorem subspaceBeta_le_of_re_inner_le {Q Ω : H →L[ℂ] H} (hQ : IsOrthProj Q)
    (hΩ : IsSubspaceTest Q Ω) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : H, Complex.re (inner ℂ x ((Ω - Q) x)) ≤ C * ‖x‖ ^ 2) :
    subspaceBeta Q Ω ≤ C ∧ 1 - C ≤ subspaceSpectralGap Q Ω := by
  have hsa : IsSelfAdjoint (Ω - Q) := hΩ.1.sub hQ.1
  have hpos : loewnerLE Q Ω := loewnerLE_of_isSubspaceTest hQ hΩ
  have hbeta : subspaceBeta Q Ω ≤ C := by
    rw [subspaceBeta_def, (Ω - Q).norm_eq_iSup_rayleighQuotient hsa.isSymmetric]
    apply ciSup_le
    intro x
    by_cases hx : x = 0
    · subst hx
      simpa [ContinuousLinearMap.rayleighQuotient] using hC
    · have hnx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      have hsym_x : Complex.re (inner ℂ ((Ω - Q) x) x) =
          Complex.re (inner ℂ x ((Ω - Q) x)) := by
        rw [← inner_conj_symm, Complex.conj_re]
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
      change |Complex.re (inner ℂ ((Ω - Q) x) x) / ‖x‖ ^ 2| ≤ C
      rw [hsym_x, abs_of_nonneg (div_nonneg (hpos x) hnx2.le)]
      exact (div_le_iff₀ hnx2).mpr (hbound x)
  exact ⟨hbeta, by rw [subspaceSpectralGap_def]; linarith⟩

/-- For a subspace test `Ω₁` of an orthogonal projector `Q` and any bounded operator `Ω₂` with
`loewnerLE Ω₁ Ω₂`, `subspaceBeta Q Ω₁ ≤ subspaceBeta Q Ω₂` and
`subspaceSpectralGap Q Ω₂ ≤ subspaceSpectralGap Q Ω₁`. -/
theorem subspaceSpectralGap_anti_of_loewnerLE {Q Ω₁ Ω₂ : H →L[ℂ] H} (hQ : IsOrthProj Q)
    (hΩ₁ : IsSubspaceTest Q Ω₁) (hle : loewnerLE Ω₁ Ω₂) :
    subspaceBeta Q Ω₁ ≤ subspaceBeta Q Ω₂ ∧
      subspaceSpectralGap Q Ω₂ ≤ subspaceSpectralGap Q Ω₁ := by
  have h := subspaceBeta_le_of_re_inner_le hQ hΩ₁ (norm_nonneg (Ω₂ - Q)) fun x ↦ by
    have h12 := hle x
    have hdecomp : Ω₂ - Q = (Ω₂ - Ω₁) + (Ω₁ - Q) := by abel
    have hre : Complex.re (inner ℂ x ((Ω₁ - Q) x)) ≤ Complex.re (inner ℂ x ((Ω₂ - Q) x)) := by
      rw [hdecomp, add_apply, inner_add_right, Complex.add_re]
      linarith
    calc
      Complex.re (inner ℂ x ((Ω₁ - Q) x)) ≤ Complex.re (inner ℂ x ((Ω₂ - Q) x)) := hre
      _ ≤ ‖inner ℂ x ((Ω₂ - Q) x)‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖(Ω₂ - Q) x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖Ω₂ - Q‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((Ω₂ - Q).le_opNorm x) (norm_nonneg x)
      _ = subspaceBeta Q Ω₂ * ‖x‖ ^ 2 := by rw [subspaceBeta_def]; ring
  exact ⟨h.1, by rw [subspaceSpectralGap_def]; exact h.2⟩

end CompleteOrder

section BasicListLemmas

private lemma commute_prodListOp_right {α : Type*} (T : H →L[ℂ] H) (f : α → (H →L[ℂ] H))
    {es : List α} (hcomm : ∀ e ∈ es, Commute T (f e)) :
    Commute T (prodListOp (es.map f)) := by
  induction es with
  | nil => exact Commute.one_right T
  | cons a as ih =>
    rw [List.map_cons, prodListOp_cons]
    exact (hcomm a List.mem_cons_self).mul_right
      (ih fun e he ↦ hcomm e (List.mem_cons_of_mem a he))

private lemma commute_list_sum_right {α : Type*} (T : H →L[ℂ] H) (f : α → (H →L[ℂ] H))
    {es : List α} (hcomm : ∀ e ∈ es, Commute T (f e)) :
    Commute T (es.map f).sum := by
  induction es with
  | nil => exact Commute.zero_right T
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons]
    exact (hcomm a List.mem_cons_self).add_right
      (ih fun e he ↦ hcomm e (List.mem_cons_of_mem a he))

private lemma prodListOp_const_one {α : Type*} (es : List α) :
    prodListOp (es.map fun _ ↦ (1 : H →L[ℂ] H)) = 1 := by
  induction es with
  | nil => rfl
  | cons _ as ih => rw [List.map_cons, prodListOp_cons, one_mul, ih]

end BasicListLemmas

section CompleteSum

variable [CompleteSpace H]

private lemma isSelfAdjoint_and_loewnerLE_zero_list_sum {α : Type*}
    (A : α → (H →L[ℂ] H)) {es : List α}
    (hsa : ∀ e ∈ es, IsSelfAdjoint (A e))
    (h0 : ∀ e ∈ es, loewnerLE 0 (A e)) :
    IsSelfAdjoint (es.map A).sum ∧ loewnerLE 0 (es.map A).sum := by
  induction es with
  | nil => exact ⟨IsSelfAdjoint.zero _, loewnerLE_refl 0⟩
  | cons a as ih =>
    rcases ih (fun e he ↦ hsa e (List.mem_cons_of_mem a he))
      (fun e he ↦ h0 e (List.mem_cons_of_mem a he)) with ⟨hsa_s, h0_s⟩
    rw [List.map_cons, List.sum_cons]
    refine ⟨(hsa a List.mem_cons_self).add hsa_s, ?_⟩
    simpa using loewnerLE_add (h0 a List.mem_cons_self) h0_s

end CompleteSum

section FinitePositive

variable [CompleteSpace H] [FiniteDimensional ℂ H]

/-- If `X` and `Y` are commuting bounded operators on a finite-dimensional complex Hilbert space
with `0 ≤ X`, `IsSelfAdjoint Y`, and `0 ≤ Y`, then `0 ≤ X * Y` in the Loewner order. -/
theorem loewnerLE_zero_mul_of_commute {X Y : H →L[ℂ] H}
    (hX0 : loewnerLE 0 X) (hY_sa : IsSelfAdjoint Y) (hY0 : loewnerLE 0 Y)
    (hcomm : Commute X Y) : loewnerLE 0 (X * Y) := by
  set n := Module.finrank ℂ H
  have hsym : (Y : H →ₗ[ℂ] H).IsSymmetric := hY_sa.isSymmetric
  let b := hsym.eigenvectorBasis (rfl : Module.finrank ℂ H = n)
  let lam := hsym.eigenvalues (rfl : Module.finrank ℂ H = n)
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := fun i ↦
    _root_.eigenvalue_nonneg_of_nonneg
      (hsym.hasEigenvalue_eigenvalues (rfl : Module.finrank ℂ H = n) i)
      fun u ↦ by simpa using hY0 u
  have hYb : ∀ i : Fin n, Y (b i) = (lam i : ℂ) • b i := fun i ↦
    hsym.apply_eigenvectorBasis (rfl : Module.finrank ℂ H = n) i
  let S : H →L[ℂ] H :=
    ∑ i : Fin n, (Real.sqrt (lam i) : ℂ) • (innerSL ℂ (b i)).smulRight (b i)
  have hS_apply : ∀ z : H, S z = ∑ i : Fin n,
      ((Real.sqrt (lam i) : ℂ) * inner ℂ (b i) z) • b i := fun z ↦ by
    simp only [S, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
  have hSb : ∀ j : Fin n, S (b j) = (Real.sqrt (lam j) : ℂ) • b j := fun j ↦ by
    rw [hS_apply, Finset.sum_eq_single j]
    · rw [b.inner_eq_one, mul_one]
    · intro i _ hij; rw [b.inner_eq_zero hij, mul_zero, zero_smul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hS_sq : S * S = Y := by
    ext z
    have hz : z = ∑ j : Fin n, b.repr z j • b j := (b.sum_repr z).symm
    conv_lhs => rw [hz]
    conv_rhs => rw [hz]
    simp only [mul_apply_eq_comp, map_sum, map_smul, hSb, hYb, smul_smul, ← Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sq, Real.sq_sqrt (hlam_nn j)]
  have hS_eig : ∀ (w : H) (μ : ℝ), 0 ≤ μ → Y w = (μ : ℂ) • w →
      S w = (Real.sqrt μ : ℂ) • w := by
    intro w μ _ hYw
    have hw : w = ∑ i : Fin n, inner ℂ (b i) w • b i := by
      simpa [OrthonormalBasis.repr_apply_apply] using (b.sum_repr w).symm
    rw [hS_apply]
    conv_rhs => rw [hw, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
    have h_in : ((lam i : ℂ) - (μ : ℂ)) * inner ℂ (b i) w = 0 := by
      have h1 : inner ℂ (b i) (Y w) = inner ℂ (Y (b i)) w := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hY_sa.adjoint_eq]
      rw [hYw, hYb i, inner_smul_right, inner_smul_left, Complex.conj_ofReal] at h1
      linear_combination h1.symm
    rcases mul_eq_zero.mp h_in with hlam_eq | hin0
    · have hR : lam i = μ := Complex.ofReal_injective (sub_eq_zero.mp hlam_eq)
      rw [hR]
    · rw [hin0, mul_zero, mul_zero]
  have hXS : X * S = S * X := by
    ext z
    have hz : z = ∑ j : Fin n, b.repr z j • b j := (b.sum_repr z).symm
    conv_lhs => rw [hz]
    conv_rhs => rw [hz]
    simp only [mul_apply_eq_comp, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (b.repr z j • ·) ?_
    have hYXbj : Y (X (b j)) = (lam j : ℂ) • X (b j) := by
      change (Y * X) (b j) = _
      rw [← hcomm.eq, mul_apply_eq_comp, hYb j, map_smul]
    rw [hSb j, map_smul, hS_eig (X (b j)) (lam j) (hlam_nn j) hYXbj]
  have hS_sym : ∀ u v : H, inner ℂ u (S v) = inner ℂ (S u) v := fun u v ↦ by
    rw [hS_apply, hS_apply, inner_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, inner_smul_left, map_mul, Complex.conj_ofReal, inner_conj_symm]
    ring
  intro x
  have hXYx : (X * Y - 0) x = S (X (S x)) := by
    rw [sub_zero, ← hS_sq, ← mul_assoc, hXS]
    rfl
  rw [hXYx, hS_sym x (X (S x))]
  simpa using hX0 (S x)

private lemma isSelfAdjoint_and_loewnerLE_zero_prodListOp {α : Type*}
    (f : α → (H →L[ℂ] H)) {es : List α} (hnd : es.Nodup)
    (hsa : ∀ e ∈ es, IsSelfAdjoint (f e))
    (h0 : ∀ e ∈ es, loewnerLE 0 (f e))
    (hcomm : ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → Commute (f e₁) (f e₂)) :
    IsSelfAdjoint (prodListOp (es.map f)) ∧ loewnerLE 0 (prodListOp (es.map f)) := by
  induction es with
  | nil =>
    refine ⟨IsSelfAdjoint.one _, fun x ↦ ?_⟩
    simp only [List.map_nil, prodListOp_nil, sub_zero, one_apply_eq_self]
    rw [inner_self_eq_norm_sq_to_K]
    exact_mod_cast sq_nonneg ‖x‖
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd'⟩
    rcases ih hnd' (fun e he ↦ hsa e (List.mem_cons_of_mem a he))
      (fun e he ↦ h0 e (List.mem_cons_of_mem a he))
      (fun e₁ h₁ e₂ h₂ hne ↦ hcomm e₁ (List.mem_cons_of_mem a h₁)
        e₂ (List.mem_cons_of_mem a h₂) hne) with ⟨hsa_as, h0_as⟩
    have hc : Commute (f a) (prodListOp (as.map f)) :=
      commute_prodListOp_right (f a) f fun e he ↦
        hcomm a List.mem_cons_self e (List.mem_cons_of_mem a he) (fun h ↦ ha_not (h ▸ he))
    rw [List.map_cons, prodListOp_cons]
    refine ⟨?_, loewnerLE_zero_mul_of_commute (h0 a List.mem_cons_self) hsa_as h0_as hc⟩
    change star (f a * prodListOp (as.map f)) = f a * prodListOp (as.map f)
    rw [star_mul, hsa_as.star_eq, (hsa a List.mem_cons_self).star_eq, hc.symm.eq]

private lemma loewnerLE_prodListOp_aux {α : Type*} (A B : α → (H →L[ℂ] H)) {es : List α}
    (hnd : es.Nodup)
    (hA_sa : ∀ e ∈ es, IsSelfAdjoint (A e))
    (hB_sa : ∀ e ∈ es, IsSelfAdjoint (B e))
    (hA0 : ∀ e ∈ es, loewnerLE 0 (A e))
    (hAB : ∀ e ∈ es, loewnerLE (A e) (B e))
    (hcommAA : ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → Commute (A e₁) (A e₂))
    (hcommBB : ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → Commute (B e₁) (B e₂))
    (hcommAB : ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → Commute (A e₁) (B e₂)) :
    loewnerLE (prodListOp (es.map A)) (prodListOp (es.map B)) := by
  induction es with
  | nil => exact loewnerLE_refl 1
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd'⟩
    have hA_sa' : ∀ e ∈ as, IsSelfAdjoint (A e) := fun e he ↦ hA_sa e (List.mem_cons_of_mem a he)
    have hB_sa' : ∀ e ∈ as, IsSelfAdjoint (B e) := fun e he ↦ hB_sa e (List.mem_cons_of_mem a he)
    have hA0' : ∀ e ∈ as, loewnerLE 0 (A e) := fun e he ↦ hA0 e (List.mem_cons_of_mem a he)
    have hAB' : ∀ e ∈ as, loewnerLE (A e) (B e) := fun e he ↦ hAB e (List.mem_cons_of_mem a he)
    have hB0' : ∀ e ∈ as, loewnerLE 0 (B e) := fun e he ↦ loewnerLE_trans (hA0' e he) (hAB' e he)
    have hcAA' : ∀ e₁ ∈ as, ∀ e₂ ∈ as, e₁ ≠ e₂ → Commute (A e₁) (A e₂) :=
      fun e₁ h₁ e₂ h₂ hne ↦ hcommAA e₁ (List.mem_cons_of_mem a h₁) e₂ (List.mem_cons_of_mem a h₂)
        hne
    have hcBB' : ∀ e₁ ∈ as, ∀ e₂ ∈ as, e₁ ≠ e₂ → Commute (B e₁) (B e₂) :=
      fun e₁ h₁ e₂ h₂ hne ↦ hcommBB e₁ (List.mem_cons_of_mem a h₁) e₂ (List.mem_cons_of_mem a h₂)
        hne
    have hcAB' : ∀ e₁ ∈ as, ∀ e₂ ∈ as, e₁ ≠ e₂ → Commute (A e₁) (B e₂) :=
      fun e₁ h₁ e₂ h₂ hne ↦ hcommAB e₁ (List.mem_cons_of_mem a h₁) e₂ (List.mem_cons_of_mem a h₂)
        hne
    rcases isSelfAdjoint_and_loewnerLE_zero_prodListOp A hnd' hA_sa' hA0' hcAA' with ⟨hPA_sa, _⟩
    rcases isSelfAdjoint_and_loewnerLE_zero_prodListOp B hnd' hB_sa' hB0' hcBB' with ⟨hPB_sa, hPB0⟩
    have hstep := ih hnd' hA_sa' hB_sa' hA0' hAB' hcAA' hcBB' hcAB'
    set PA := prodListOp (as.map A)
    set PB := prodListOp (as.map B)
    have hc_Ba_PB : Commute (B a - A a) PB :=
      (commute_prodListOp_right (B a) B fun e he ↦ hcommBB a List.mem_cons_self
        e (List.mem_cons_of_mem a he) (fun h ↦ ha_not (h ▸ he))).sub_left
      (commute_prodListOp_right (A a) B fun e he ↦ hcommAB a List.mem_cons_self
        e (List.mem_cons_of_mem a he) (fun h ↦ ha_not (h ▸ he)))
    have hc_Aa_diff : Commute (A a) (PB - PA) :=
      (commute_prodListOp_right (A a) B fun e he ↦ hcommAB a List.mem_cons_self
        e (List.mem_cons_of_mem a he) (fun h ↦ ha_not (h ▸ he))).sub_right
      (commute_prodListOp_right (A a) A fun e he ↦ hcommAA a List.mem_cons_self
        e (List.mem_cons_of_mem a he) (fun h ↦ ha_not (h ▸ he)))
    have hterm1 : loewnerLE 0 ((B a - A a) * PB) :=
      loewnerLE_zero_mul_of_commute (fun x ↦ by simpa using hAB a List.mem_cons_self x)
        hPB_sa hPB0 hc_Ba_PB
    have hterm2 : loewnerLE 0 (A a * (PB - PA)) :=
      loewnerLE_zero_mul_of_commute (hA0 a List.mem_cons_self)
        (hPB_sa.sub hPA_sa) (fun x ↦ by simpa using hstep x) hc_Aa_diff
    rw [List.map_cons, List.map_cons, prodListOp_cons, prodListOp_cons]
    intro x
    have hsplit : B a * PB - A a * PA = (B a - A a) * PB + A a * (PB - PA) := by noncomm_ring
    rw [hsplit, add_apply, inner_add_right, Complex.add_re]
    have h1 := hterm1 x
    have h2 := hterm2 x
    simp only [sub_zero] at h1 h2
    linarith

/-- Product monotonicity in the Loewner order for pairwise-commuting positive self-adjoint
operators `0 ≤ A e ≤ B e` indexed by a duplicate-free list `es`. -/
theorem loewnerLE_prodListOp {α : Type*} (A B : α → (H →L[ℂ] H)) {es : List α}
    (hnd : es.Nodup)
    (hA_sa : ∀ e ∈ es, IsSelfAdjoint (A e))
    (hB_sa : ∀ e ∈ es, IsSelfAdjoint (B e))
    (hA0 : ∀ e ∈ es, loewnerLE 0 (A e))
    (hAB : ∀ e ∈ es, loewnerLE (A e) (B e))
    (hcommAA : ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → Commute (A e₁) (A e₂))
    (hcommBB : ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → Commute (B e₁) (B e₂))
    (hcommAB : ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → Commute (A e₁) (B e₂)) :
    IsSelfAdjoint (prodListOp (es.map A)) ∧
      loewnerLE 0 (prodListOp (es.map A)) ∧
      loewnerLE (prodListOp (es.map A)) (prodListOp (es.map B)) := by
  rcases isSelfAdjoint_and_loewnerLE_zero_prodListOp A hnd hA_sa hA0 hcommAA with ⟨hPA_sa, hPA0⟩
  exact ⟨hPA_sa, hPA0,
    loewnerLE_prodListOp_aux A B hnd hA_sa hB_sa hA0 hAB hcommAA hcommBB hcommAB⟩

/-- Operator AM-GM inequality in the Loewner order: for a nonempty duplicate-free list `es` of
pairwise-commuting self-adjoint contractions `0 ≤ A e ≤ 1`,
`loewnerLE ((es.length : ℂ) • prodListOp (es.map A)) (es.map A).sum` and
`loewnerLE (prodListOp (es.map A)) (((1 / (es.length : ℝ) : ℂ)) • (es.map A).sum)`. -/
theorem loewnerLE_prod_le_avg_of_commute {α : Type*} (A : α → (H →L[ℂ] H)) {es : List α}
    (hnd : es.Nodup) (hne : 1 ≤ es.length)
    (hsa : ∀ e ∈ es, IsSelfAdjoint (A e))
    (h0 : ∀ e ∈ es, loewnerLE 0 (A e))
    (h1 : ∀ e ∈ es, loewnerLE (A e) 1)
    (hcomm : ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → Commute (A e₁) (A e₂)) :
    loewnerLE ((es.length : ℂ) • prodListOp (es.map A)) (es.map A).sum ∧
      loewnerLE (prodListOp (es.map A)) (((1 / (es.length : ℝ) : ℂ)) • (es.map A).sum) := by
  have hmain : loewnerLE ((es.length : ℂ) • prodListOp (es.map A)) (es.map A).sum := by
    induction es with
    | nil => simp at hne
    | cons a as ih =>
      cases as with
      | nil =>
        simp [loewnerLE_refl]
      | cons b rest =>
        set as := b :: rest
        rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd'⟩
        have hsa' : ∀ e ∈ as, IsSelfAdjoint (A e) :=
          fun e he ↦ hsa e (List.mem_cons_of_mem a he)
        have h0' : ∀ e ∈ as, loewnerLE 0 (A e) :=
          fun e he ↦ h0 e (List.mem_cons_of_mem a he)
        have h1' : ∀ e ∈ as, loewnerLE (A e) 1 :=
          fun e he ↦ h1 e (List.mem_cons_of_mem a he)
        have hc' : ∀ e₁ ∈ as, ∀ e₂ ∈ as, e₁ ≠ e₂ → Commute (A e₁) (A e₂) :=
          fun e₁ h₁ e₂ h₂ hne' ↦ hcomm e₁ (List.mem_cons_of_mem a h₁)
            e₂ (List.mem_cons_of_mem a h₂) hne'
        have hstep := ih hnd' (by simp [as]) hsa' h0' h1' hc'
        set P := prodListOp (as.map A)
        set S := (as.map A).sum
        set r := as.length
        rcases loewnerLE_prodListOp A (fun _ ↦ (1 : H →L[ℂ] H)) hnd' hsa'
          (fun _ _ ↦ IsSelfAdjoint.one _) h0' h1' hc'
          (fun _ _ _ _ _ ↦ Commute.one_left _) (fun _ _ _ _ _ ↦ Commute.one_right _)
          with ⟨hP_sa, _, hP1_raw⟩
        rw [prodListOp_const_one] at hP1_raw
        rcases isSelfAdjoint_and_loewnerLE_zero_list_sum A hsa' h0' with ⟨hS_sa, hS0⟩
        have hc_a_P : Commute (A a) P :=
          commute_prodListOp_right (A a) A fun e he ↦
            hcomm a List.mem_cons_self e (List.mem_cons_of_mem a he) (fun h ↦ ha_not (h ▸ he))
        have hc_a_S : Commute (A a) S :=
          commute_list_sum_right (A a) A fun e he ↦
            hcomm a List.mem_cons_self e (List.mem_cons_of_mem a he) (fun h ↦ ha_not (h ▸ he))
        have hSrP_sa : IsSelfAdjoint (S - (r : ℂ) • P) := by
          refine hS_sa.sub ?_
          change star ((r : ℂ) • P) = (r : ℂ) • P
          rw [star_smul, Complex.star_def, Complex.conj_natCast, hP_sa.star_eq]
        have ht1 : loewnerLE 0 (A a * (S - (r : ℂ) • P)) :=
          loewnerLE_zero_mul_of_commute (h0 a List.mem_cons_self) hSrP_sa
            (fun x ↦ by simpa using hstep x) (hc_a_S.sub_right (hc_a_P.smul_right (r : ℂ)))
        have ht2 : loewnerLE 0 (S * (1 - A a)) :=
          loewnerLE_zero_mul_of_commute hS0 ((IsSelfAdjoint.one _).sub (hsa a List.mem_cons_self))
            (fun x ↦ by simpa using h1 a List.mem_cons_self x)
            ((Commute.one_right S).sub_right hc_a_S.symm)
        have ht3 : loewnerLE 0 (A a * (1 - P)) :=
          loewnerLE_zero_mul_of_commute (h0 a List.mem_cons_self)
            ((IsSelfAdjoint.one _).sub hP_sa) (fun x ↦ by simpa using hP1_raw x)
            ((Commute.one_right (A a)).sub_right hc_a_P)
        have hid : (A a + S) - (((r + 1 : ℕ) : ℂ) • (A a * P)) =
            A a * (S - (r : ℂ) • P) + S * (1 - A a) + A a * (1 - P) := by
          have hAS : S * A a = A a * S := hc_a_S.symm.eq
          push_cast
          rw [add_smul, one_smul, mul_sub, mul_smul_comm, mul_sub, mul_one, hAS, mul_sub, mul_one]
          abel
        change loewnerLE (((r + 1 : ℕ) : ℂ) • (A a * P)) (A a + S)
        intro x
        rw [hid, add_apply, add_apply, inner_add_right, inner_add_right,
          Complex.add_re, Complex.add_re]
        have h1x := ht1 x; have h2x := ht2 x; have h3x := ht3 x
        simp only [sub_zero] at h1x h2x h3x
        linarith
  refine ⟨hmain, ?_⟩
  have hlen_pos : (0 : ℝ) < (es.length : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsmul := loewnerLE_smul_of_nonneg (c := 1 / (es.length : ℝ)) (by positivity) hmain
  have hcancel : ((1 / (es.length : ℝ) : ℝ) : ℂ) • ((es.length : ℂ) • prodListOp (es.map A)) =
      prodListOp (es.map A) := by
    rw [smul_smul]
    have hc : ((1 / (es.length : ℝ) : ℝ) : ℂ) * (es.length : ℂ) = 1 := by
      exact_mod_cast one_div_mul_cancel hlen_pos.ne'
    rw [hc, one_smul]
  rw [hcancel] at hsmul
  simpa using hsmul

end FinitePositive

end CommutingPositiveOperators

section BondAndMatchingProtocols

variable {V : Type*}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A local bond verification protocol on a hypergraph `G` for a frustration-free Hamiltonian
`ham : FrustrationFreeHam E(G) H`: each `Ω_bond e` is a subspace test for the bond ground projector
`Q_e = 1 - P_e`, and operators on vertex-disjoint hyperedges commute. -/
structure IsLocalBondProtocol [CompleteSpace H] (G : Hypergraph V) [Fintype E(G)]
    (ham : FrustrationFreeHam E(G) H) (Ω_bond : E(G) → (H →L[ℂ] H)) : Prop where
  /-- Each bond operator `Ω_bond e` is a subspace test for `1 - ham.proj e`. -/
  isSubspaceTest_bond : ∀ e : E(G), IsSubspaceTest (1 - ham.proj e) (Ω_bond e)
  /-- Projectors `ham.proj e₁` and `ham.proj e₂` on vertex-disjoint hyperedges commute. -/
  commute_proj : ∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (ham.proj e₁) (ham.proj e₂)
  /-- Bond verification operators `Ω_bond e₁` and `Ω_bond e₂` on vertex-disjoint hyperedges
  commute. -/
  commute_bond : ∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (Ω_bond e₁) (Ω_bond e₂)
  /-- A bond verification operator `Ω_bond e₁` commutes with `ham.proj e₂` on a disjoint
  hyperedge. -/
  commute_bond_proj : ∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (Ω_bond e₁) (ham.proj e₂)

theorem isLocalBondProtocol_iff [CompleteSpace H] (G : Hypergraph V) [Fintype E(G)]
    (ham : FrustrationFreeHam E(G) H) (Ω_bond : E(G) → (H →L[ℂ] H)) :
    IsLocalBondProtocol G ham Ω_bond ↔
      (∀ e : E(G), IsSubspaceTest (1 - ham.proj e) (Ω_bond e)) ∧
      (∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (ham.proj e₁) (ham.proj e₂)) ∧
      (∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (Ω_bond e₁) (Ω_bond e₂)) ∧
      (∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (Ω_bond e₁) (ham.proj e₂)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Ideal bond projectors `Ω_bond e = 1 - ham.proj e` form a local bond protocol whenever
projectors on disjoint hyperedges commute. -/
theorem isLocalBondProtocol_ideal [CompleteSpace H] (G : Hypergraph V) [Fintype E(G)]
    (ham : FrustrationFreeHam E(G) H)
    (hcomm : ∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (ham.proj e₁) (ham.proj e₂)) :
    IsLocalBondProtocol G ham (fun e ↦ 1 - ham.proj e) where
  isSubspaceTest_bond e :=
    let hQ := (ham.isOrthProj_proj e).one_sub
    ⟨hQ.1, hQ.loewnerLE_zero_and_one.1, hQ.loewnerLE_zero_and_one.2, hQ.2⟩
  commute_proj := hcomm
  commute_bond _ _ hd :=
    (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hcomm hd))
  commute_bond_proj _ _ hd := (Commute.one_left _).sub_left (hcomm hd)

/-- Homogeneous bond verification operators `Ω_bond e = (1 - P_e) + λ_e P_e` (`0 ≤ λ_e ≤ 1`) form
a local bond protocol whenever projectors on disjoint hyperedges commute. -/
theorem isLocalBondProtocol_of_homogeneous [CompleteSpace H] (G : Hypergraph V) [Fintype E(G)]
    (ham : FrustrationFreeHam E(G) H) {lam : E(G) → ℝ}
    (hlam0 : ∀ e, 0 ≤ lam e) (hlam1 : ∀ e, lam e ≤ 1)
    (hcomm : ∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (ham.proj e₁) (ham.proj e₂)) :
    IsLocalBondProtocol G ham (fun e ↦ (1 - ham.proj e) + (lam e : ℂ) • ham.proj e) where
  isSubspaceTest_bond e := by
    have hP := ham.isOrthProj_proj e
    have hQ := hP.one_sub
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine hQ.1.add ?_
      change star ((lam e : ℂ) • ham.proj e) = (lam e : ℂ) • ham.proj e
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, hP.1.star_eq]
    · simpa using loewnerLE_add hQ.loewnerLE_zero_and_one.1
        (by simpa using loewnerLE_smul_of_nonneg (hlam0 e) hP.loewnerLE_zero_and_one.1)
    · intro x
      have hid : (1 : H →L[ℂ] H) - ((1 - ham.proj e) + (lam e : ℂ) • ham.proj e) =
          ((1 - lam e : ℝ) : ℂ) • ham.proj e := by
        push_cast; rw [sub_smul, one_smul]; abel
      rw [hid]
      simpa using loewnerLE_smul_of_nonneg (sub_nonneg.mpr (hlam1 e))
        hP.loewnerLE_zero_and_one.1 x
    · have hPQ : ham.proj e * (1 - ham.proj e) = 0 := by
        rw [mul_sub, mul_one, hP.2, sub_self]
      rw [add_mul, hQ.2, smul_mul_assoc, hPQ, smul_zero, add_zero]
  commute_proj := hcomm
  commute_bond _ _ hd := by
    have hc := hcomm hd
    have hcQ : Commute (1 - ham.proj _) (1 - ham.proj _) :=
      (Commute.one_left _).sub_left ((Commute.one_right _).sub_right hc)
    have hcQP : Commute (1 - ham.proj _) (ham.proj _) := (Commute.one_left _).sub_left hc
    have hcPQ : Commute (ham.proj _) (1 - ham.proj _) := (Commute.one_right _).sub_right hc
    exact (hcQ.add_right (hcQP.smul_right _)).add_left
      ((hcPQ.add_right (hc.smul_right _)).smul_left _)
  commute_bond_proj _ _ hd :=
    ((Commute.one_left _).sub_left (hcomm hd)).add_left ((hcomm hd).smul_left _)

section BondGap

variable (G : Hypergraph V) [Fintype E(G)]

/-- Maximum bond second-eigenvalue parameter `\beta_E = \max_{e \in E} \beta_e` (`0` when `E(G)` is
empty). -/
noncomputable def maxBondBeta [CompleteSpace H] (ham : FrustrationFreeHam E(G) H)
    (Ω_bond : E(G) → (H →L[ℂ] H)) : ℝ :=
  if h : (Finset.univ : Finset E(G)).Nonempty then
    Finset.univ.sup' h fun e : E(G) ↦ subspaceBeta (1 - ham.proj e) (Ω_bond e)
  else 0

lemma maxBondBeta_def [CompleteSpace H] (ham : FrustrationFreeHam E(G) H)
    (Ω_bond : E(G) → (H →L[ℂ] H)) :
    maxBondBeta G ham Ω_bond =
      if h : (Finset.univ : Finset E(G)).Nonempty then
        Finset.univ.sup' h fun e : E(G) ↦ subspaceBeta (1 - ham.proj e) (Ω_bond e)
      else 0 := by
  rfl

/-- Minimum bond spectral gap `\nu_E = 1 - \beta_E = \min_{e \in E} \nu_e` (`1` when `E(G)` is
empty). -/
noncomputable def minBondSpectralGap [CompleteSpace H] (ham : FrustrationFreeHam E(G) H)
    (Ω_bond : E(G) → (H →L[ℂ] H)) : ℝ :=
  1 - maxBondBeta G ham Ω_bond

lemma minBondSpectralGap_def [CompleteSpace H] (ham : FrustrationFreeHam E(G) H)
    (Ω_bond : E(G) → (H →L[ℂ] H)) :
    minBondSpectralGap G ham Ω_bond = 1 - maxBondBeta G ham Ω_bond := by
  rfl

/-- `0 ≤ maxBondBeta G ham Ω_bond`. -/
@[simp]
theorem maxBondBeta_nonneg [CompleteSpace H] (ham : FrustrationFreeHam E(G) H)
    (Ω_bond : E(G) → (H →L[ℂ] H)) : 0 ≤ maxBondBeta G ham Ω_bond := by
  rw [maxBondBeta_def]
  split_ifs with h
  · obtain ⟨e, he⟩ := h
    exact (norm_nonneg _).trans
      (Finset.le_sup' (fun e : E(G) ↦ subspaceBeta (1 - ham.proj e) (Ω_bond e)) he)
  · exact le_rfl

/-- Every bond `e : E(G)` satisfies `subspaceBeta (1 - ham.proj e) (Ω_bond e) ≤ maxBondBeta`. -/
theorem subspaceBeta_le_maxBondBeta [CompleteSpace H] (ham : FrustrationFreeHam E(G) H)
    (Ω_bond : E(G) → (H →L[ℂ] H)) (e : E(G)) :
    subspaceBeta (1 - ham.proj e) (Ω_bond e) ≤ maxBondBeta G ham Ω_bond := by
  rw [maxBondBeta_def]
  split_ifs with h
  · exact Finset.le_sup' (fun e : E(G) ↦ subspaceBeta (1 - ham.proj e) (Ω_bond e))
      (Finset.mem_univ e)
  · exact absurd ⟨e, Finset.mem_univ e⟩ h

/-- Every bond `e : E(G)` satisfies `minBondSpectralGap ≤ subspaceSpectralGap (1 - P_e) (Ω_e)`. -/
theorem minBondSpectralGap_le_bond [CompleteSpace H] (ham : FrustrationFreeHam E(G) H)
    (Ω_bond : E(G) → (H →L[ℂ] H)) (e : E(G)) :
    minBondSpectralGap G ham Ω_bond ≤ subspaceSpectralGap (1 - ham.proj e) (Ω_bond e) := by
  rw [minBondSpectralGap_def, subspaceSpectralGap_def]
  linarith [subspaceBeta_le_maxBondBeta G ham Ω_bond e]

/-- For a local bond protocol, `maxBondBeta G ham Ω_bond ≤ 1` and
`0 ≤ minBondSpectralGap G ham Ω_bond`. -/
theorem maxBondBeta_le_one [CompleteSpace H] {ham : FrustrationFreeHam E(G) H}
    {Ω_bond : E(G) → (H →L[ℂ] H)} (hprot : IsLocalBondProtocol G ham Ω_bond) :
    maxBondBeta G ham Ω_bond ≤ 1 ∧ 0 ≤ minBondSpectralGap G ham Ω_bond := by
  have hle : maxBondBeta G ham Ω_bond ≤ 1 := by
    rw [maxBondBeta_def]
    split_ifs with h
    · refine (Finset.sup'_le_iff h _).mpr fun e _ ↦ ?_
      have hQ := (ham.isOrthProj_proj e).one_sub
      have hΩ := hprot.isSubspaceTest_bond e
      rw [subspaceBeta_def]
      refine norm_le_one_of_loewnerLE_one (hΩ.1.sub hQ.1)
        (fun x ↦ by simpa using loewnerLE_of_isSubspaceTest hQ hΩ x) fun x ↦ ?_
      have h1 := hΩ.2.2.1 x
      have h0 := hQ.loewnerLE_zero_and_one.1 x
      simp only [sub_apply, one_apply_eq_self, sub_zero, inner_sub_right, Complex.sub_re] at h1 h0 ⊢
      linarith
    · exact zero_le_one
  exact ⟨hle, by rw [minBondSpectralGap_def]; linarith⟩

/-- For ideal bond projectors `Ω_bond e = 1 - ham.proj e`, `maxBondBeta = 0`. -/
@[simp]
theorem maxBondBeta_ideal [CompleteSpace H] (ham : FrustrationFreeHam E(G) H) :
    maxBondBeta G ham (fun e ↦ 1 - ham.proj e) = 0 := by
  apply le_antisymm _ (maxBondBeta_nonneg G ham _)
  rw [maxBondBeta_def]
  split_ifs with h
  · exact (Finset.sup'_le_iff h _).mpr fun e _ ↦ by simp [subspaceBeta_def]
  · exact le_rfl

/-- For ideal bond projectors `Ω_bond e = 1 - ham.proj e`, `minBondSpectralGap = 1`. -/
@[simp]
theorem minBondSpectralGap_ideal [CompleteSpace H] (ham : FrustrationFreeHam E(G) H) :
    minBondSpectralGap G ham (fun e ↦ 1 - ham.proj e) = 1 := by
  rw [minBondSpectralGap_def, maxBondBeta_ideal, sub_zero]

/-- Bond operator upper bound `\Omega_e \le Q_e + \beta_E P_e` in the Loewner order. -/
theorem bond_loewnerLE_proj_add_beta [CompleteSpace H] {ham : FrustrationFreeHam E(G) H}
    {Ω_bond : E(G) → (H →L[ℂ] H)} (hprot : IsLocalBondProtocol G ham Ω_bond) (e : E(G)) :
    loewnerLE (Ω_bond e)
      ((1 - ham.proj e) + (maxBondBeta G ham Ω_bond : ℂ) • ham.proj e) := by
  set P := ham.proj e
  set Q := 1 - P
  have hP : IsOrthProj P := ham.isOrthProj_proj e
  have hQ : IsOrthProj Q := hP.one_sub
  have hΩ : IsSubspaceTest Q (Ω_bond e) := hprot.isSubspaceTest_bond e
  have hcomp : Ω_bond e - Q = P * Ω_bond e * P := by
    simpa [Q] using sub_proj_eq_comp_one_sub hQ hΩ
  have hinner_eq : ∀ x : H,
      inner ℂ x ((Ω_bond e - Q) x) = inner ℂ (P x) ((Ω_bond e - Q) (P x)) := fun x ↦ by
    have hPP : P (P x) = P x := DFunLike.congr_fun hP.2 x
    calc
      inner ℂ x ((Ω_bond e - Q) x) = inner ℂ x ((P * Ω_bond e * P) x) := by rw [hcomp]
      _ = inner ℂ x (P.adjoint (Ω_bond e (P x))) := by rw [hP.1.adjoint_eq]; rfl
      _ = inner ℂ (P x) (Ω_bond e (P x)) :=
        ContinuousLinearMap.adjoint_inner_right P x (Ω_bond e (P x))
      _ = inner ℂ (P (P x)) (Ω_bond e (P (P x))) := by rw [hPP]
      _ = inner ℂ (P x) (P.adjoint (Ω_bond e (P (P x)))) :=
        (ContinuousLinearMap.adjoint_inner_right P (P x) (Ω_bond e (P (P x)))).symm
      _ = inner ℂ (P x) ((P * Ω_bond e * P) (P x)) := by rw [hP.1.adjoint_eq]; rfl
      _ = inner ℂ (P x) ((Ω_bond e - Q) (P x)) := by rw [← hcomp]
  intro x
  have hsplit : (Q + (maxBondBeta G ham Ω_bond : ℂ) • P) - Ω_bond e =
      (maxBondBeta G ham Ω_bond : ℂ) • P - (Ω_bond e - Q) := by abel
  rw [hsplit, sub_apply, smul_apply, inner_sub_right, inner_smul_right, Complex.sub_re,
    Complex.re_ofReal_mul, ← hP.norm_sq_eq_re_inner x]
  have hle_beta : Complex.re (inner ℂ x ((Ω_bond e - Q) x)) ≤
      subspaceBeta Q (Ω_bond e) * ‖P x‖ ^ 2 := by
    rw [hinner_eq x]
    calc
      Complex.re (inner ℂ (P x) ((Ω_bond e - Q) (P x))) ≤
          ‖inner ℂ (P x) ((Ω_bond e - Q) (P x))‖ := Complex.re_le_norm _
      _ ≤ ‖P x‖ * ‖(Ω_bond e - Q) (P x)‖ := norm_inner_le_norm _ _
      _ ≤ ‖P x‖ * (‖Ω_bond e - Q‖ * ‖P x‖) :=
        mul_le_mul_of_nonneg_left ((Ω_bond e - Q).le_opNorm (P x)) (norm_nonneg _)
      _ = subspaceBeta Q (Ω_bond e) * ‖P x‖ ^ 2 := by rw [subspaceBeta_def]; ring
  have hmono : subspaceBeta Q (Ω_bond e) * ‖P x‖ ^ 2 ≤ maxBondBeta G ham Ω_bond * ‖P x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (subspaceBeta_le_maxBondBeta G ham Ω_bond e) (sq_nonneg _)
  linarith

end BondGap

/-- Finite set of hyperedge subtypes belonging to a subset `M ⊆ Set V`. -/
noncomputable def edgeFinsetOfSet (G : Hypergraph V) [Fintype E(G)] (M : Set (Set V)) :
    Finset E(G) := by
  classical
  exact Finset.univ.filter fun e : E(G) ↦ e.1 ∈ M

@[simp]
theorem mem_edgeFinsetOfSet (G : Hypergraph V) [Fintype E(G)] (M : Set (Set V)) (e : E(G)) :
    e ∈ edgeFinsetOfSet G M ↔ e.1 ∈ M := by
  classical
  rw [edgeFinsetOfSet]
  simp

/-- Card of `edgeFinsetOfSet G M` equals `M.ncard` whenever `M ⊆ E(G)`. -/
theorem card_edgeFinsetOfSet_eq_ncard (G : Hypergraph V) [Fintype E(G)] {M : Set (Set V)}
    (hM : M ⊆ E(G)) : #(edgeFinsetOfSet G M) = M.ncard := by
  classical
  have hfin : M.Finite := (Set.toFinite E(G)).subset hM
  rw [Set.ncard_eq_toFinset_card M hfin]
  refine Finset.card_bij (fun e _ ↦ e.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro e he
    exact hfin.mem_toFinset.mpr ((mem_edgeFinsetOfSet G M e).mp he)
  · intro s hs
    have hsM : s ∈ M := hfin.mem_toFinset.mp hs
    exact ⟨⟨s, hM hsM⟩, (mem_edgeFinsetOfSet G M ⟨s, hM hsM⟩).mpr hsM, rfl⟩

/-- Matching test operator `T_M = ∏_{e ∈ M} Ω_e`, defined as the ordered product over
`edgeFinsetOfSet G M` (independent of ordering on any matching under a local bond protocol). -/
noncomputable def matchingTestOp (G : Hypergraph V) [Fintype E(G)]
    (Ω_bond : E(G) → (H →L[ℂ] H)) (M : Set (Set V)) : H →L[ℂ] H :=
  prodListOp ((edgeFinsetOfSet G M).toList.map Ω_bond)

lemma matchingTestOp_def (G : Hypergraph V) [Fintype E(G)]
    (Ω_bond : E(G) → (H →L[ℂ] H)) (M : Set (Set V)) :
    matchingTestOp G Ω_bond M = prodListOp ((edgeFinsetOfSet G M).toList.map Ω_bond) := by
  rfl

/-- Ideal matching projector `\Pi_M = ∏_{e ∈ M} (1 - P_e)`. -/
noncomputable def idealMatchingProj [CompleteSpace H] (G : Hypergraph V) [Fintype E(G)]
    (ham : FrustrationFreeHam E(G) H) (M : Set (Set V)) : H →L[ℂ] H :=
  matchingTestOp G (fun e ↦ 1 - ham.proj e) M

lemma idealMatchingProj_def [CompleteSpace H] (G : Hypergraph V) [Fintype E(G)]
    (ham : FrustrationFreeHam E(G) H) (M : Set (Set V)) :
    idealMatchingProj G ham M = matchingTestOp G (fun e ↦ 1 - ham.proj e) M := by
  rfl

/-- Matching verification operator `\Omega(\mathcal{M}, p) = ∑_l p_l T_{M_l}`. -/
noncomputable def matchingVerificationOp (G : Hypergraph V) [Fintype E(G)]
    (Ω_bond : E(G) → (H →L[ℂ] H)) {m : ℕ} (M : Fin m → Set (Set V)) (p : Fin m → ℝ) :
    H →L[ℂ] H :=
  verificationOp p (fun l ↦ matchingTestOp G Ω_bond (M l))

lemma matchingVerificationOp_def (G : Hypergraph V) [Fintype E(G)]
    (Ω_bond : E(G) → (H →L[ℂ] H)) {m : ℕ} (M : Fin m → Set (Set V)) (p : Fin m → ℝ) :
    matchingVerificationOp G Ω_bond M p =
      verificationOp p (fun l ↦ matchingTestOp G Ω_bond (M l)) := by
  rfl

/-- Uniform matching verification operator `\Omega(\mathcal{M}) = (1 / m) ∑_l T_{M_l}`. -/
noncomputable def uniformMatchingVerificationOp (G : Hypergraph V) [Fintype E(G)]
    (Ω_bond : E(G) → (H →L[ℂ] H)) {m : ℕ} (M : Fin m → Set (Set V)) : H →L[ℂ] H :=
  matchingVerificationOp G Ω_bond M (fun _ ↦ 1 / (m : ℝ))

lemma uniformMatchingVerificationOp_def (G : Hypergraph V) [Fintype E(G)]
    (Ω_bond : E(G) → (H →L[ℂ] H)) {m : ℕ} (M : Fin m → Set (Set V)) :
    uniformMatchingVerificationOp G Ω_bond M =
      matchingVerificationOp G Ω_bond M (fun _ ↦ 1 / (m : ℝ)) := by
  rfl

/-- Ideal uniform matching verification operator `\Omega_0(\mathcal{M}) = (1 / m) ∑_l \Pi_{M_l}`. -/
noncomputable def idealMatchingVerificationOp [CompleteSpace H] (G : Hypergraph V) [Fintype E(G)]
    (ham : FrustrationFreeHam E(G) H) {m : ℕ} (M : Fin m → Set (Set V)) : H →L[ℂ] H :=
  uniformMatchingVerificationOp G (fun e ↦ 1 - ham.proj e) M

lemma idealMatchingVerificationOp_def [CompleteSpace H] (G : Hypergraph V) [Fintype E(G)]
    (ham : FrustrationFreeHam E(G) H) {m : ℕ} (M : Fin m → Set (Set V)) :
    idealMatchingVerificationOp G ham M =
      uniformMatchingVerificationOp G (fun e ↦ 1 - ham.proj e) M := by
  rfl

section MatchingResults

variable (G : Hypergraph V) [Fintype E(G)]

/-- On a singleton matching `{e.1}`, `matchingTestOp G Ω_bond {e.1} = Ω_bond e`. -/
theorem matchingTestOp_singleton (Ω_bond : E(G) → (H →L[ℂ] H)) (e : E(G)) :
    matchingTestOp G Ω_bond {e.1} = Ω_bond e := by
  rw [matchingTestOp_def]
  have hfs : edgeFinsetOfSet G {e.1} = {e} := by
    ext e'
    simp [Subtype.ext_iff]
  rw [hfs, Finset.toList_singleton, List.map_singleton, prodListOp_singleton]

section MatchingComplete

variable [CompleteSpace H]

/-- Any duplicate-free list `es` enumerating a matching `M` yields the same `matchingTestOp`. -/
theorem matchingTestOp_eq_prodListOp {ham : FrustrationFreeHam E(G) H}
    {Ω_bond : E(G) → (H →L[ℂ] H)} (hprot : IsLocalBondProtocol G ham Ω_bond)
    {M : Set (Set V)} (hM : IsHypergraphMatching G M) {es : List E(G)} (hnd : es.Nodup)
    (hmem : ∀ e : E(G), e ∈ es ↔ e.1 ∈ M) :
    matchingTestOp G Ω_bond M = prodListOp (es.map Ω_bond) := by
  rw [matchingTestOp_def]
  have hperm : (edgeFinsetOfSet G M).toList.Perm es :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd).mpr fun e ↦ by
      rw [Finset.mem_toList, mem_edgeFinsetOfSet, hmem e]
  refine prodListOp_perm_of_commute Ω_bond hperm fun e₁ he₁ e₂ he₂ hne ↦ ?_
  have h1 : e₁.1 ∈ M := (mem_edgeFinsetOfSet G M e₁).mp (Finset.mem_toList.mp he₁)
  have h2 : e₂.1 ∈ M := (mem_edgeFinsetOfSet G M e₂).mp (Finset.mem_toList.mp he₂)
  exact hprot.commute_bond (hM.2 h1 h2 (Subtype.coe_ne_coe.mpr hne))

/-- On a matching `M`, `idealMatchingProj G ham M` is independent of list ordering. -/
theorem idealMatchingProj_eq_prodListOp {ham : FrustrationFreeHam E(G) H}
    (hcomm : ∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (ham.proj e₁) (ham.proj e₂))
    {M : Set (Set V)} (hM : IsHypergraphMatching G M) {es : List E(G)} (hnd : es.Nodup)
    (hmem : ∀ e : E(G), e ∈ es ↔ e.1 ∈ M) :
    idealMatchingProj G ham M = prodListOp (es.map fun e ↦ 1 - ham.proj e) :=
  matchingTestOp_eq_prodListOp G (isLocalBondProtocol_ideal G ham hcomm) hM hnd hmem

end MatchingComplete

section MatchingProperties

variable [CompleteSpace H] [FiniteDimensional ℂ H]

/-- On a matching `M`, `idealMatchingProj G ham M` is an orthogonal projector, and
`(1 - Q₀) * Π_M * (1 - Q₀) = Π_M - Q₀` is also an orthogonal projector. -/
theorem idealMatchingProj_isOrthProj {ham : FrustrationFreeHam E(G) H}
    (hcomm : ∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (ham.proj e₁) (ham.proj e₂))
    {M : Set (Set V)} (hM : IsHypergraphMatching G M) :
    IsOrthProj (idealMatchingProj G ham M) ∧
      (1 - ham.groundProjector) * idealMatchingProj G ham M * (1 - ham.groundProjector) =
        idealMatchingProj G ham M - ham.groundProjector ∧
      IsOrthProj (idealMatchingProj G ham M - ham.groundProjector) := by
  rw [idealMatchingProj_def, matchingTestOp_def]
  refine coarseProjector_sub_groundProjector ham (edgeFinsetOfSet G M).toList ?_
  intro e₁ he₁ e₂ he₂
  by_cases hne : e₁ = e₂
  · subst hne; exact Commute.refl _
  · have h1 : e₁.1 ∈ M := (mem_edgeFinsetOfSet G M e₁).mp (Finset.mem_toList.mp he₁)
    have h2 : e₂.1 ∈ M := (mem_edgeFinsetOfSet G M e₂).mp (Finset.mem_toList.mp he₂)
    exact hcomm (hM.2 h1 h2 (Subtype.coe_ne_coe.mpr hne))

/-- For a local bond protocol and any matching `M`, `matchingTestOp G Ω_bond M` is a subspace test
for `ham.groundProjector`. -/
theorem isSubspaceTest_matchingTestOp {ham : FrustrationFreeHam E(G) H}
    {Ω_bond : E(G) → (H →L[ℂ] H)} (hprot : IsLocalBondProtocol G ham Ω_bond)
    {M : Set (Set V)} (hM : IsHypergraphMatching G M) :
    IsSubspaceTest ham.groundProjector (matchingTestOp G Ω_bond M) := by
  rw [matchingTestOp_def]
  set es := (edgeFinsetOfSet G M).toList
  have hnd : es.Nodup := Finset.nodup_toList _
  have hc : ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → Commute (Ω_bond e₁) (Ω_bond e₂) := by
    intro e₁ he₁ e₂ he₂ hne
    have h1 : e₁.1 ∈ M := (mem_edgeFinsetOfSet G M e₁).mp (Finset.mem_toList.mp he₁)
    have h2 : e₂.1 ∈ M := (mem_edgeFinsetOfSet G M e₂).mp (Finset.mem_toList.mp he₂)
    exact hprot.commute_bond (hM.2 h1 h2 (Subtype.coe_ne_coe.mpr hne))
  rcases loewnerLE_prodListOp Ω_bond (fun _ ↦ (1 : H →L[ℂ] H)) hnd
    (fun e _ ↦ (hprot.isSubspaceTest_bond e).1) (fun _ _ ↦ IsSelfAdjoint.one _)
    (fun e _ ↦ (hprot.isSubspaceTest_bond e).2.1) (fun e _ ↦ (hprot.isSubspaceTest_bond e).2.2.1)
    hc (fun _ _ _ _ _ ↦ Commute.one_left _) (fun _ _ _ _ _ ↦ Commute.one_right _)
    with ⟨hsa, h0, h1_raw⟩
  rw [prodListOp_const_one] at h1_raw
  refine ⟨hsa, h0, h1_raw, ?_⟩
  have hmul : ∀ ls : List E(G), prodListOp (ls.map Ω_bond) * ham.groundProjector =
      ham.groundProjector := fun ls ↦ by
    induction ls with
    | nil => simp
    | cons e ls ih =>
      rw [List.map_cons, prodListOp_cons, mul_assoc, ih]
      have hQeQ0 : (1 - ham.proj e) * ham.groundProjector = ham.groundProjector := by
        rw [sub_mul, one_mul, ham.proj_mul_groundProjector e, sub_zero]
      calc
        Ω_bond e * ham.groundProjector =
            Ω_bond e * ((1 - ham.proj e) * ham.groundProjector) := by rw [hQeQ0]
        _ = (Ω_bond e * (1 - ham.proj e)) * ham.groundProjector := (mul_assoc ..).symm
        _ = (1 - ham.proj e) * ham.groundProjector := by rw [(hprot.isSubspaceTest_bond e).2.2.2]
        _ = ham.groundProjector := hQeQ0
  exact hmul es

/-- Any probability-weighted matching verification operator is a subspace test for
`ham.groundProjector`. -/
theorem isSubspaceTest_matchingVerificationOp {ham : FrustrationFreeHam E(G) H}
    {Ω_bond : E(G) → (H →L[ℂ] H)} (hprot : IsLocalBondProtocol G ham Ω_bond)
    {m : ℕ} {M : Fin m → Set (Set V)} (hM : ∀ l, IsHypergraphMatching G (M l))
    {p : Fin m → ℝ} (hp0 : ∀ l, 0 ≤ p l) (hpsum : ∑ l : Fin m, p l = 1) :
    IsSubspaceTest ham.groundProjector (matchingVerificationOp G Ω_bond M p) :=
  isSubspaceTest_verificationOp hp0 hpsum fun l ↦ isSubspaceTest_matchingTestOp G hprot (hM l)

/-- For `1 ≤ m`, the uniform matching verification operator is a subspace test for
`ham.groundProjector`. -/
theorem isSubspaceTest_uniformMatchingVerificationOp {ham : FrustrationFreeHam E(G) H}
    {Ω_bond : E(G) → (H →L[ℂ] H)} (hprot : IsLocalBondProtocol G ham Ω_bond)
    {m : ℕ} (hm : 1 ≤ m) {M : Fin m → Set (Set V)} (hM : ∀ l, IsHypergraphMatching G (M l)) :
    IsSubspaceTest ham.groundProjector (uniformMatchingVerificationOp G Ω_bond M) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  exact isSubspaceTest_matchingVerificationOp G hprot hM (fun _ ↦ by positivity)
    (by simp [hm_pos.ne'])

/-- Key operator inequality for matching tests:
`T_M ≤ Π_M + β_E (1 - Π_M) = ν_E Π_M + β_E`. -/
theorem matchingTestOp_loewnerLE_ideal {ham : FrustrationFreeHam E(G) H}
    {Ω_bond : E(G) → (H →L[ℂ] H)} (hprot : IsLocalBondProtocol G ham Ω_bond)
    {M : Set (Set V)} (hM : IsHypergraphMatching G M) :
    loewnerLE (matchingTestOp G Ω_bond M)
      ((minBondSpectralGap G ham Ω_bond : ℂ) • idealMatchingProj G ham M +
        (maxBondBeta G ham Ω_bond : ℂ) • (1 : H →L[ℂ] H)) := by
  set β := maxBondBeta G ham Ω_bond
  have hβ0 : 0 ≤ β := maxBondBeta_nonneg G ham Ω_bond
  have hβ1 : β ≤ 1 := (maxBondBeta_le_one G hprot).1
  set es := (edgeFinsetOfSet G M).toList
  have hnd : es.Nodup := Finset.nodup_toList _
  let B : E(G) → (H →L[ℂ] H) := fun e ↦ (1 - ham.proj e) + (β : ℂ) • ham.proj e
  have hB_prot : IsLocalBondProtocol G ham B :=
    isLocalBondProtocol_of_homogeneous G ham (fun _ ↦ hβ0) (fun _ ↦ hβ1) hprot.commute_proj
  have hdisj : ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → Disjoint e₁.1 e₂.1 := fun e₁ he₁ e₂ he₂ hne ↦
    hM.2 ((mem_edgeFinsetOfSet G M e₁).mp (Finset.mem_toList.mp he₁))
      ((mem_edgeFinsetOfSet G M e₂).mp (Finset.mem_toList.mp he₂)) (Subtype.coe_ne_coe.mpr hne)
  have hstep1 : loewnerLE (prodListOp (es.map Ω_bond)) (prodListOp (es.map B)) :=
    (loewnerLE_prodListOp Ω_bond B hnd
      (fun e _ ↦ (hprot.isSubspaceTest_bond e).1)
      (fun e _ ↦ (hB_prot.isSubspaceTest_bond e).1)
      (fun e _ ↦ (hprot.isSubspaceTest_bond e).2.1)
      (fun e _ ↦ bond_loewnerLE_proj_add_beta G hprot e)
      (fun e₁ h₁ e₂ h₂ hne ↦ hprot.commute_bond (hdisj e₁ h₁ e₂ h₂ hne))
      (fun e₁ h₁ e₂ h₂ hne ↦ hB_prot.commute_bond (hdisj e₁ h₁ e₂ h₂ hne))
      (fun e₁ h₁ e₂ h₂ hne ↦ by
        have hd := hdisj e₁ h₁ e₂ h₂ hne
        have hc := hprot.commute_bond_proj hd
        exact ((Commute.one_right _).sub_right hc).add_right (hc.smul_right (β : ℂ)))).2.2
  have hstep2 : ∀ ls : List E(G), ls.Nodup →
      (∀ e₁ ∈ ls, ∀ e₂ ∈ ls, e₁ ≠ e₂ → Disjoint e₁.1 e₂.1) →
      loewnerLE (prodListOp (ls.map B))
        (prodListOp (ls.map fun e ↦ 1 - ham.proj e) +
          (β : ℂ) • (1 - prodListOp (ls.map fun e ↦ 1 - ham.proj e))) := by
    intro ls
    induction ls with
    | nil =>
      intro _ _
      simp [loewnerLE_refl]
    | cons a as ih =>
      intro hnd_ls hd_ls
      rcases List.nodup_cons.mp hnd_ls with ⟨ha_not, hnd_as⟩
      have hd_as : ∀ e₁ ∈ as, ∀ e₂ ∈ as, e₁ ≠ e₂ → Disjoint e₁.1 e₂.1 :=
        fun e₁ h₁ e₂ h₂ hne ↦ hd_ls e₁ (List.mem_cons_of_mem a h₁)
          e₂ (List.mem_cons_of_mem a h₂) hne
      have hih := ih hnd_as hd_as
      set Qa := 1 - ham.proj a
      set Pia := prodListOp (as.map fun e ↦ 1 - ham.proj e)
      set Ba := B a
      set R := prodListOp (as.map B)
      have hQa : IsOrthProj Qa := (ham.isOrthProj_proj a).one_sub
      have hPia : IsOrthProj Pia := (coarseProjector_sub_groundProjector ham as fun e₁ h₁ e₂ h₂ ↦ by
        by_cases hne : e₁ = e₂
        · subst hne; exact Commute.refl _
        · exact hprot.commute_proj (hd_as e₁ h₁ e₂ h₂ hne)).1
      have hc_a_as : ∀ e ∈ as, Commute (ham.proj a) (ham.proj e) := fun e he ↦
        hprot.commute_proj (hd_ls a List.mem_cons_self e (List.mem_cons_of_mem a he)
          (fun h ↦ ha_not (h ▸ he)))
      have hc_Qa_Pia : Commute Qa Pia :=
        commute_prodListOp_right Qa (fun e ↦ 1 - ham.proj e) fun e he ↦
          (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc_a_as e he))
      have hc_Ba_R : Commute Ba R :=
        commute_prodListOp_right Ba B fun e he ↦
          hB_prot.commute_bond (hd_ls a List.mem_cons_self e (List.mem_cons_of_mem a he)
            (fun h ↦ ha_not (h ▸ he)))
      have hc_Ba_Pia : Commute Ba Pia := by
        have h1 : Commute (ham.proj a) Pia :=
          commute_prodListOp_right (ham.proj a) (fun e ↦ 1 - ham.proj e) fun e he ↦
            (Commute.one_right _).sub_right (hc_a_as e he)
        exact hc_Qa_Pia.add_left (h1.smul_left (β : ℂ))
      have hRHS_sa : IsSelfAdjoint (Pia + (β : ℂ) • (1 - Pia)) := by
        refine hPia.1.add ?_
        change star ((β : ℂ) • (1 - Pia)) = (β : ℂ) • (1 - Pia)
        rw [star_smul, Complex.star_def, Complex.conj_ofReal, hPia.one_sub.1.star_eq]
      have hR_sa : IsSelfAdjoint R :=
        (isSelfAdjoint_and_loewnerLE_zero_prodListOp B hnd_as
          (fun e _ ↦ (hB_prot.isSubspaceTest_bond e).1)
          (fun e _ ↦ (hB_prot.isSubspaceTest_bond e).2.1)
          (fun e₁ h₁ e₂ h₂ hne ↦ hB_prot.commute_bond (hd_as e₁ h₁ e₂ h₂ hne))).1
      have hBa_mul_ih : loewnerLE (Ba * R) (Ba * (Pia + (β : ℂ) • (1 - Pia))) := by
        have hdiff_sa : IsSelfAdjoint ((Pia + (β : ℂ) • (1 - Pia)) - R) := hRHS_sa.sub hR_sa
        have hcomm_diff : Commute Ba ((Pia + (β : ℂ) • (1 - Pia)) - R) :=
          (hc_Ba_Pia.add_right
            (((Commute.one_right Ba).sub_right hc_Ba_Pia).smul_right (β : ℂ))).sub_right hc_Ba_R
        have hpos := loewnerLE_zero_mul_of_commute (hB_prot.isSubspaceTest_bond a).2.1
          hdiff_sa (fun x ↦ by simpa using hih x) hcomm_diff
        intro x
        have heq : Ba * (Pia + (β : ℂ) • (1 - Pia)) - Ba * R =
            Ba * ((Pia + (β : ℂ) • (1 - Pia)) - R) := (mul_sub ..).symm
        rw [heq]
        simpa using hpos x
      have hbeta_sq : loewnerLE (Ba * (Pia + (β : ℂ) • (1 - Pia)))
          (Qa * Pia + (β : ℂ) • (1 - Qa * Pia)) := by
        have hdiff : (Qa * Pia + (β : ℂ) • (1 - Qa * Pia)) - Ba * (Pia + (β : ℂ) • (1 - Pia)) =
            ((β * (1 - β) : ℝ) : ℂ) • ((1 - Qa) * (1 - Pia)) := by
          have hBa_eq : Ba = Qa + (β : ℂ) • (1 - Qa) := by simp [Ba, B, Qa]
          have h1Pi : 1 - Qa * Pia = Qa * (1 - Pia) + (1 - Qa) * Pia + (1 - Qa) * (1 - Pia) := by
            noncomm_ring
          rw [hBa_eq, h1Pi]
          simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul]
          have hcoef : (β : ℂ) • ((1 - Qa) * (1 - Pia)) -
              ((β : ℂ) * (β : ℂ)) • ((1 - Qa) * (1 - Pia)) =
              ((β * (1 - β) : ℝ) : ℂ) • ((1 - Qa) * (1 - Pia)) := by
            rw [← sub_smul]
            congr 1
            push_cast
            ring
          rw [← hcoef]
          abel
        have horth_prod : IsOrthProj ((1 - Qa) * (1 - Pia)) :=
          hQa.one_sub.mul_of_commute hPia.one_sub
            ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right hc_Qa_Pia))
        have hcoef_nn : 0 ≤ β * (1 - β) := mul_nonneg hβ0 (sub_nonneg.mpr hβ1)
        intro x
        rw [hdiff]
        simpa using loewnerLE_smul_of_nonneg hcoef_nn horth_prod.loewnerLE_zero_and_one.1 x
      rw [List.map_cons, List.map_cons, prodListOp_cons, prodListOp_cons]
      exact loewnerLE_trans hBa_mul_ih hbeta_sq
  have hcomb := loewnerLE_trans hstep1 (hstep2 es hnd hdisj)
  have hrewrite : prodListOp (es.map fun e ↦ 1 - ham.proj e) +
      (β : ℂ) • (1 - prodListOp (es.map fun e ↦ 1 - ham.proj e)) =
      (minBondSpectralGap G ham Ω_bond : ℂ) • idealMatchingProj G ham M +
        (β : ℂ) • (1 : H →L[ℂ] H) := by
    rw [idealMatchingProj_def, matchingTestOp_def, minBondSpectralGap_def]
    push_cast
    rw [sub_smul, one_smul, smul_sub]
    abel
  rwa [hrewrite, ← matchingTestOp_def] at hcomb

/-- Uniform matching operator Loewner bound:
`\Omega(\mathcal{M}) \le \nu_E \Omega_0(\mathcal{M}) + \beta_E I`. -/
theorem uniformMatchingVerificationOp_loewnerLE_ideal {ham : FrustrationFreeHam E(G) H}
    {Ω_bond : E(G) → (H →L[ℂ] H)} (hprot : IsLocalBondProtocol G ham Ω_bond)
    {m : ℕ} (hm : 1 ≤ m) {M : Fin m → Set (Set V)} (hM : ∀ l, IsHypergraphMatching G (M l)) :
    loewnerLE (uniformMatchingVerificationOp G Ω_bond M)
      ((minBondSpectralGap G ham Ω_bond : ℂ) • idealMatchingVerificationOp G ham M +
        (maxBondBeta G ham Ω_bond : ℂ) • (1 : H →L[ℂ] H)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_le : ∀ (f g : Fin m → (H →L[ℂ] H)), (∀ l, loewnerLE (f l) (g l)) →
      loewnerLE (∑ l : Fin m, f l) (∑ l : Fin m, g l) := fun f g hfg x ↦ by
    have hdiff : ∑ l : Fin m, g l - ∑ l : Fin m, f l = ∑ l : Fin m, (g l - f l) := by
      rw [Finset.sum_sub_distrib]
    rw [hdiff]
    simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
    exact Finset.sum_nonneg fun l _ ↦ hfg l x
  have hterm : ∀ l : Fin m,
      loewnerLE (((1 / (m : ℝ) : ℝ) : ℂ) • matchingTestOp G Ω_bond (M l))
        (((1 / (m : ℝ) : ℝ) : ℂ) •
          ((minBondSpectralGap G ham Ω_bond : ℂ) • idealMatchingProj G ham (M l) +
            (maxBondBeta G ham Ω_bond : ℂ) • (1 : H →L[ℂ] H))) := fun l ↦
    loewnerLE_smul_of_nonneg (by positivity) (matchingTestOp_loewnerLE_ideal G hprot (hM l))
  have hle := hsum_le _ _ hterm
  have hrhs :
      ∑ l : Fin m, ((1 / (m : ℝ) : ℝ) : ℂ) •
          ((minBondSpectralGap G ham Ω_bond : ℂ) • idealMatchingProj G ham (M l) +
            (maxBondBeta G ham Ω_bond : ℂ) • (1 : H →L[ℂ] H)) =
        (minBondSpectralGap G ham Ω_bond : ℂ) • idealMatchingVerificationOp G ham M +
          (maxBondBeta G ham Ω_bond : ℂ) • (1 : H →L[ℂ] H) := by
    have h1 : (m : ℂ) * ((1 / (m : ℝ) : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_one_div_cancel hm_pos.ne'
    have hpart1 :
        ∑ l : Fin m, ((1 / (m : ℝ) : ℝ) : ℂ) •
            ((minBondSpectralGap G ham Ω_bond : ℂ) • idealMatchingProj G ham (M l)) =
          (minBondSpectralGap G ham Ω_bond : ℂ) • idealMatchingVerificationOp G ham M := by
      rw [idealMatchingVerificationOp_def, uniformMatchingVerificationOp_def,
        matchingVerificationOp_def, verificationOp_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [idealMatchingProj_def, smul_comm]
    have hpart2 :
        ∑ _l : Fin m, ((1 / (m : ℝ) : ℝ) : ℂ) •
            ((maxBondBeta G ham Ω_bond : ℂ) • (1 : H →L[ℂ] H)) =
          (maxBondBeta G ham Ω_bond : ℂ) • (1 : H →L[ℂ] H) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, smul_smul, h1, one_mul]
    simp only [smul_add, Finset.sum_add_distrib, hpart1, hpart2]
  rw [hrhs] at hle
  simpa [uniformMatchingVerificationOp_def, matchingVerificationOp_def, verificationOp_def]
    using hle

/-- Reduction of uniform matching verification spectral gap to the ideal matching protocol:
`\nu_E * \nu(\Omega_0(\mathcal{M})) \le \nu(\Omega(\mathcal{M}))`. -/
theorem uniformMatchingVerificationOp_spectralGap_ge {ham : FrustrationFreeHam E(G) H}
    {Ω_bond : E(G) → (H →L[ℂ] H)} (hprot : IsLocalBondProtocol G ham Ω_bond)
    {m : ℕ} (hm : 1 ≤ m) {M : Fin m → Set (Set V)} (hM : ∀ l, IsHypergraphMatching G (M l)) :
    minBondSpectralGap G ham Ω_bond *
        subspaceSpectralGap ham.groundProjector (idealMatchingVerificationOp G ham M) ≤
      subspaceSpectralGap ham.groundProjector (uniformMatchingVerificationOp G Ω_bond M) := by
  have hQ0 : IsOrthProj ham.groundProjector := isOrthProj_starProjection ham.groundSpace
  have hΩ_test : IsSubspaceTest ham.groundProjector (uniformMatchingVerificationOp G Ω_bond M) :=
    isSubspaceTest_uniformMatchingVerificationOp G hprot hm hM
  have hΩ0_test : IsSubspaceTest ham.groundProjector (idealMatchingVerificationOp G ham M) :=
    isSubspaceTest_uniformMatchingVerificationOp G
      (isLocalBondProtocol_ideal G ham hprot.commute_proj) hm hM
  have hν_nn : 0 ≤ minBondSpectralGap G ham Ω_bond := (maxBondBeta_le_one G hprot).2
  have hβ_nn : 0 ≤ maxBondBeta G ham Ω_bond := maxBondBeta_nonneg G ham Ω_bond
  set νE := minBondSpectralGap G ham Ω_bond
  set βE := maxBondBeta G ham Ω_bond
  set Ω := uniformMatchingVerificationOp G Ω_bond M
  set Ω0 := idealMatchingVerificationOp G ham M
  set C := νE * subspaceBeta ham.groundProjector Ω0 + βE
  have hC_nn : 0 ≤ C := add_nonneg (mul_nonneg hν_nn (norm_nonneg _)) hβ_nn
  have hle_op := uniformMatchingVerificationOp_loewnerLE_ideal G hprot hm hM
  have hbound : ∀ x : H,
      Complex.re (inner ℂ x ((Ω - ham.groundProjector) x)) ≤ C * ‖x‖ ^ 2 := by
    intro x
    set y := (1 - ham.groundProjector) x
    have hcomp := sub_proj_eq_comp_one_sub hQ0 hΩ_test
    have hadj : (1 - ham.groundProjector).adjoint = 1 - ham.groundProjector :=
      hQ0.one_sub.1.adjoint_eq
    have hy_inner : inner ℂ x ((Ω - ham.groundProjector) x) = inner ℂ y (Ω y) := by
      calc
        inner ℂ x ((Ω - ham.groundProjector) x) =
            inner ℂ x (((1 - ham.groundProjector) * Ω * (1 - ham.groundProjector)) x) := by
          rw [hcomp]
        _ = inner ℂ x ((1 - ham.groundProjector).adjoint (Ω y)) := by rw [hadj]; rfl
        _ = inner ℂ y (Ω y) := ContinuousLinearMap.adjoint_inner_right _ x (Ω y)
    have hcomp0 := sub_proj_eq_comp_one_sub hQ0 hΩ0_test
    have hy_inner0 : inner ℂ y ((Ω0 - ham.groundProjector) y) = inner ℂ y (Ω0 y) := by
      have hidem : (1 - ham.groundProjector) y = y := DFunLike.congr_fun hQ0.one_sub.2 x
      calc
        inner ℂ y ((Ω0 - ham.groundProjector) y) =
            inner ℂ y ((1 - ham.groundProjector) (Ω0 ((1 - ham.groundProjector) y))) := by
          rw [hcomp0]; rfl
        _ = inner ℂ y ((1 - ham.groundProjector).adjoint (Ω0 y)) := by rw [hadj, hidem]
        _ = inner ℂ ((1 - ham.groundProjector) y) (Ω0 y) :=
          ContinuousLinearMap.adjoint_inner_right _ y (Ω0 y)
        _ = inner ℂ y (Ω0 y) := by rw [hidem]
    have hle_y := hle_op y
    simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self, inner_sub_right,
      inner_add_right, inner_smul_right, Complex.sub_re, Complex.add_re,
      Complex.re_ofReal_mul] at hle_y
    have hyy : Complex.re (inner ℂ y y) = ‖y‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hΩ0_y : Complex.re (inner ℂ y (Ω0 y)) ≤
        subspaceBeta ham.groundProjector Ω0 * ‖y‖ ^ 2 := by
      rw [← hy_inner0]
      calc
        Complex.re (inner ℂ y ((Ω0 - ham.groundProjector) y)) ≤
            ‖inner ℂ y ((Ω0 - ham.groundProjector) y)‖ := Complex.re_le_norm _
        _ ≤ ‖y‖ * ‖(Ω0 - ham.groundProjector) y‖ := norm_inner_le_norm _ _
        _ ≤ ‖y‖ * (‖Ω0 - ham.groundProjector‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left ((Ω0 - ham.groundProjector).le_opNorm y) (norm_nonneg _)
        _ = subspaceBeta ham.groundProjector Ω0 * ‖y‖ ^ 2 := by rw [subspaceBeta_def]; ring
    have hy_le_x : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hQ0.one_sub.norm_apply_le x) 2
    rw [hy_inner]
    have h1 : Complex.re (inner ℂ y (Ω y)) ≤ C * ‖y‖ ^ 2 := by
      rw [hyy] at hle_y
      nlinarith [mul_le_mul_of_nonneg_left hΩ0_y hν_nn]
    exact h1.trans (mul_le_mul_of_nonneg_left hy_le_x hC_nn)
  have hgap := (subspaceBeta_le_of_re_inner_le hQ0 hΩ_test hC_nn hbound).2
  have hνβ : νE + βE = 1 := by
    dsimp [νE, βE]
    rw [minBondSpectralGap_def]
    ring
  rw [subspaceSpectralGap_def]
  have hcalc : νE * (1 - subspaceBeta ham.groundProjector Ω0) = 1 - C := by
    dsimp [C]; linarith
  linarith

/-- A state `φ` passes `matchingTestOp G Ω_bond M` with certainty (`T_M φ = φ`) iff it lies in the
kernel of `ham.proj e` for every `e ∈ M`, provided every bond test has positive spectral gap
(`minBondSpectralGap G ham Ω_bond > 0`). -/
theorem matchingTestOp_apply_eq_self_iff {ham : FrustrationFreeHam E(G) H}
    {Ω_bond : E(G) → (H →L[ℂ] H)} (hprot : IsLocalBondProtocol G ham Ω_bond)
    (hν_pos : 0 < minBondSpectralGap G ham Ω_bond)
    {M : Set (Set V)} (hM : IsHypergraphMatching G M) (φ : H) :
    matchingTestOp G Ω_bond M φ = φ ↔ ∀ e : E(G), e.1 ∈ M → ham.proj e φ = 0 := by
  have hPi := idealMatchingProj_isOrthProj G hprot.commute_proj hM
  have hPi_eq : ∀ u : H,
      idealMatchingProj G ham M u = u ↔ ∀ e : E(G), e.1 ∈ M → ham.proj e u = 0 := by
    intro u
    rw [idealMatchingProj_def, matchingTestOp_def]
    constructor
    · intro hfix e heM
      have he_mem : e ∈ (edgeFinsetOfSet G M).toList :=
        Finset.mem_toList.mpr ((mem_edgeFinsetOfSet G M e).mpr heM)
      have hmul_e : (1 - ham.proj e) *
          prodListOp ((edgeFinsetOfSet G M).toList.map fun e' ↦ 1 - ham.proj e') =
          prodListOp ((edgeFinsetOfSet G M).toList.map fun e' ↦ 1 - ham.proj e') := by
        obtain ⟨ls₁, ls₂, hsplit⟩ := List.append_of_mem he_mem
        have hperm : (edgeFinsetOfSet G M).toList.Perm (e :: (ls₁ ++ ls₂)) := by
          rw [hsplit]
          exact List.perm_middle
        have heq := prodListOp_perm_of_commute (fun e' ↦ 1 - ham.proj e') hperm
          fun e₁ h₁ e₂ h₂ hne ↦
            (Commute.one_left _).sub_left ((Commute.one_right _).sub_right
              (hprot.commute_proj (hM.2
                ((mem_edgeFinsetOfSet G M e₁).mp (Finset.mem_toList.mp h₁))
                ((mem_edgeFinsetOfSet G M e₂).mp (Finset.mem_toList.mp h₂))
                (Subtype.coe_ne_coe.mpr hne))))
        rw [heq, List.map_cons, prodListOp_cons, ← mul_assoc, (ham.isOrthProj_proj e).one_sub.2]
      have h1e : (1 - ham.proj e) u = u := by
        have h2 := DFunLike.congr_fun hmul_e u
        rw [mul_apply_eq_comp, hfix] at h2
        exact h2
      rw [sub_apply, one_apply_eq_self, sub_eq_self] at h1e
      exact h1e
    · intro hker
      have hfold : ∀ ls : List E(G), (∀ e ∈ ls, ham.proj e u = 0) →
          prodListOp (ls.map fun e ↦ 1 - ham.proj e) u = u := fun ls ↦ by
        induction ls with
        | nil => intro _; simp
        | cons e ls ih =>
          intro hls
          rw [List.map_cons, prodListOp_cons, mul_apply_eq_comp,
            ih fun e' he' ↦ hls e' (List.mem_cons_of_mem e he'),
            sub_apply, one_apply_eq_self, hls e List.mem_cons_self, sub_zero]
      exact hfold _ fun e he ↦ hker e ((mem_edgeFinsetOfSet G M e).mp (Finset.mem_toList.mp he))
  rw [← hPi_eq φ]
  constructor
  · intro hT
    have hle := matchingTestOp_loewnerLE_ideal G hprot hM φ
    rw [sub_apply, add_apply, smul_apply, smul_apply, one_apply_eq_self, hT,
      inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      ← hPi.1.norm_sq_eq_re_inner φ] at hle
    have hφφ : Complex.re (inner ℂ φ φ) = ‖φ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hφφ] at hle
    have hνβ : minBondSpectralGap G ham Ω_bond + maxBondBeta G ham Ω_bond = 1 := by
      rw [minBondSpectralGap_def]; ring
    have hpyth := hPi.1.norm_sq_add_norm_sq_one_sub φ
    have hzero_sq : ‖(1 - idealMatchingProj G ham M) φ‖ ^ 2 = 0 := by
      have hnonneg : 0 ≤ ‖(1 - idealMatchingProj G ham M) φ‖ ^ 2 := sq_nonneg _
      nlinarith
    have hzero : (1 - idealMatchingProj G ham M) φ = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hzero_sq)
    rw [sub_apply, one_apply_eq_self, sub_eq_zero] at hzero
    exact hzero.symm
  · intro hfix
    have hker := (hPi_eq φ).mp hfix
    rw [matchingTestOp_def]
    have hfold : ∀ ls : List E(G), (∀ e ∈ ls, ham.proj e φ = 0) →
        prodListOp (ls.map Ω_bond) φ = φ := fun ls ↦ by
      induction ls with
      | nil => intro _; simp
      | cons e ls ih =>
        intro hls
        rw [List.map_cons, prodListOp_cons, mul_apply_eq_comp,
          ih fun e' he' ↦ hls e' (List.mem_cons_of_mem e he')]
        have hQe : (1 - ham.proj e) φ = φ := by
          rw [sub_apply, one_apply_eq_self, hls e List.mem_cons_self, sub_zero]
        calc
          Ω_bond e φ = Ω_bond e ((1 - ham.proj e) φ) := by rw [hQe]
          _ = (Ω_bond e * (1 - ham.proj e)) φ := rfl
          _ = (1 - ham.proj e) φ := by rw [(hprot.isSubspaceTest_bond e).2.2.2]
          _ = φ := hQe
    exact hfold _ fun e he ↦ hker e ((mem_edgeFinsetOfSet G M e).mp (Finset.mem_toList.mp he))

end MatchingProperties

end MatchingResults

end BondAndMatchingProtocols

end Papers.arxiv_2206_15292
