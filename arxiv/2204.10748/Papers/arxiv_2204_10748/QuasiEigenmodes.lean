/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, P. Collet, S. Méléard,
   "Large population limit of the spectrum of killed birth-and-death processes",
   arXiv:2204.10748, https://arxiv.org/abs/2204.10748, DOI:
   https://doi.org/10.1016/j.jfa.2023.110092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectralGap

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectralCutoff
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov

/-!
# Quasi-Eigenvalues, Quasi-Eigenvectors, and Fréchet–Kolmogorov–Riesz Compactness

This module formalizes Appendix A (`\label{yaspectre}`, `\label{approxvp}`) and Section 5.1
(`\label{KFR}`) of Chazottes–Collet–Méléard (arXiv:2204.10748):

* Spectrum localization from an unbounded self-adjoint quasi-eigenvector (`\label{yaspectre}`);
* Eigenvector approximation for simple discrete self-adjoint operators under a spectral gap
  bound (`\label{approxvp}`);
* The sequential Fréchet–Kolmogorov–Riesz compactness criterion in $L^2(\mathbb{R}; \mathbb{C})$
  (`\label{KFR}`).

## Main declarations

* `Papers.«arxiv-2204.10748».exists_mem_spectrum_Icc_of_norm_apply_sub_le`: spectrum localization
  from a quasi-eigenvector.
* `Papers.«arxiv-2204.10748».exists_eigenpair_norm_sub_le_of_norm_apply_sub_le`,
  `Papers.«arxiv-2204.10748».exists_eigenpair_norm_sub_le_of_local_gap`: eigenvector approximation
  under a global or local spectral gap.
* `Papers.«arxiv-2204.10748».exists_subseq_tendsto_of_unifTail_of_unifShift`: sequential
  Fréchet–Kolmogorov–Riesz compactness in $L^2(\mathbb{R}; \mathbb{C})$.

## Source correspondence

* `\label{yaspectre}`: `exists_mem_spectrum_Icc_of_norm_apply_sub_le`.
* `\label{approxvp}`: `exists_eigenpair_norm_sub_le_of_norm_apply_sub_le`,
  `exists_eigenpair_norm_sub_le_of_local_gap`.
* `\label{KFR}`: `exists_subseq_tendsto_of_unifTail_of_unifShift`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2204_10748

section AppendixA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `A : H →ₗ.[ℂ] H` is self-adjoint, `u ∈ D(A)` has norm `1`, and `‖A u - ω • u‖ ≤ ε` for
`ω : ℝ` and `ε > 0`, then `A.spectrum ∩ [ω - ε, ω + ε]` is nonempty. -/
theorem exists_mem_spectrum_Icc_of_norm_apply_sub_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {u : A.domain} (hu : ‖(u : H)‖ = 1) {ω ε : ℝ} (hε : 0 < ε)
    (hqu : ‖A u - (ω : ℂ) • (u : H)‖ ≤ ε) :
    ∃ lam ∈ Set.Icc (ω - ε) (ω + ε), (lam : ℂ) ∈ A.spectrum := by
  by_contra! hno
  have hsub : Set.Icc (ω - ε) (ω + ε) ⊆ (fun t : ℝ ↦ (t : ℂ)) ⁻¹' A.resolventSet :=
    fun t ht ↦ not_not.mp ((A.mem_spectrum_iff (t : ℂ)).not.mp (hno t ht))
  have hopen : IsOpen ((fun t : ℝ ↦ (t : ℂ)) ⁻¹' A.resolventSet) :=
    (LinearPMap.isOpen_resolventSet A).preimage Complex.continuous_ofReal
  obtain ⟨δ, hδ0, hball⟩ := isCompact_Icc.exists_thickening_subset_open hopen hsub
  have hgap : ∀ t : ℝ, |t - ω| < ε + δ / 2 → (t : ℂ) ∉ A.spectrum := by
    intro t ht
    set y : ℝ := max (ω - ε) (min t (ω + ε))
    have hy_mem : y ∈ Set.Icc (ω - ε) (ω + ε) :=
      ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    have hdist : dist t y < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      rw [abs_sub_lt_iff] at ht
      dsimp only [y]
      rcases le_total t (ω + ε) with h1 | h1
      · rw [min_eq_left h1]
        rcases le_total (ω - ε) t with h2 | h2
        · rw [max_eq_right h2]; constructor <;> linarith
        · rw [max_eq_left h2]; constructor <;> linarith
      · rw [min_eq_right h1, max_eq_right (by linarith)]
        constructor <;> linarith
    have hres : (t : ℂ) ∈ A.resolventSet := hball (Metric.mem_thickening_iff.mpr ⟨y, hy_mem, hdist⟩)
    exact (A.mem_spectrum_iff (t : ℂ)).not.mpr (not_not.mpr hres)
  have hbound := hA.mul_norm_le_norm_smul_sub_of_spectrum_gap (by linarith : 0 < ε + δ / 2) hgap u
  rw [hu, mul_one, norm_sub_rev] at hbound
  linarith

private lemma inner_basis_smul_sub_apply {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {κ : Type*} (b : HilbertBasis κ ℂ H) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (μ : ℝ) (u : A.domain) (k : κ) :
    ⟪b k, (μ : ℂ) • (u : H) - A u⟫_ℂ = ((μ - lam k : ℝ) : ℂ) * ⟪b k, (u : H)⟫_ℂ := by
  obtain ⟨hk, hbk⟩ := hb k
  have hsym := (hA.isFormalAdjoint ⟨b k, hk⟩ u).symm
  rw [inner_sub_right, inner_smul_right, hsym, hbk, inner_smul_left, Complex.conj_ofReal]
  push_cast
  ring

private lemma exists_mem_eigenbasis_of_mem_spectrum {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {κ : Type*} (b : HilbertBasis κ ℂ H) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {μ : ℝ} (hμ : (μ : ℂ) ∈ A.spectrum) :
    ∃ k : κ, lam k = μ := by
  by_contra! hne
  have hnorth := hcomp.northcott_norm_of_orthonormal b.orthonormal hb
  have hfin : ({k : κ | |lam k - μ| ≤ 1} : Set κ).Finite := by
    refine (Set.finite_coe_iff.mp (hnorth.finite_le (|μ| + 1))).subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs] at hk ⊢
    calc |lam k| = |(lam k - μ) + μ| := by ring_nf
      _ ≤ |lam k - μ| + |μ| := abs_add_le _ _
      _ ≤ 1 + |μ| := by linarith
      _ = |μ| + 1 := by ring
  obtain ⟨c, hc0, hc⟩ : ∃ c > 0, ∀ k : κ, c ≤ |μ - lam k| := by
    by_cases hnon : ({k : κ | |lam k - μ| ≤ 1} : Set κ).Nonempty
    · obtain ⟨k₀, _, hmin⟩ := hfin.toFinset.exists_min_image (fun k ↦ |lam k - μ|)
        (by obtain ⟨x, hx⟩ := hnon; exact ⟨x, hfin.mem_toFinset.mpr hx⟩)
      have hpos : 0 < |lam k₀ - μ| := abs_pos.mpr (sub_ne_zero.mpr (hne k₀))
      refine ⟨min 1 |lam k₀ - μ|, lt_min one_pos hpos, fun k ↦ ?_⟩
      rw [abs_sub_comm μ (lam k)]
      by_cases hk : |lam k - μ| ≤ 1
      · exact (min_le_right _ _).trans (hmin k (hfin.mem_toFinset.mpr hk))
      · exact (min_le_left _ _).trans (not_le.mp hk).le
    · rw [Set.not_nonempty_iff_eq_empty] at hnon
      refine ⟨1, one_pos, fun k ↦ ?_⟩
      by_contra hlt
      have hk : k ∈ ({k : κ | |lam k - μ| ≤ 1} : Set κ) := by
        rw [Set.mem_ofPred_eq, abs_sub_comm]
        exact (not_le.mp hlt).le
      rw [hnon] at hk
      exact Set.notMem_empty k hk
  have hbound : ∀ u : A.domain, c * ‖(u : H)‖ ≤ ‖(μ : ℂ) • (u : H) - A u‖ := by
    intro u
    have hsq : (c * ‖(u : H)‖) ^ 2 ≤ ‖(μ : ℂ) • (u : H) - A u‖ ^ 2 := by
      rw [mul_pow, ← b.tsum_norm_sq_inner (u : H), ← b.tsum_norm_sq_inner ((μ : ℂ) • (u : H) - A u),
        ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k ↦ ?_)
        ((b.summable_norm_sq_inner (u : H)).mul_left (c ^ 2))
        (b.summable_norm_sq_inner ((μ : ℂ) • (u : H) - A u))
      rw [inner_basis_smul_sub_apply hA b hb μ u k, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0.le (hc k) 2) (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (mul_nonneg hc0.le (norm_nonneg _)) (norm_nonneg _)
      two_ne_zero).mp hsq
  have hres : (μ : ℂ) ∈ A.resolventSet := hA.mem_resolventSet_of_norm_le hc0 hbound
  exact (A.mem_spectrum_iff _).mp hμ hres

/-- Local-gap eigenvector approximation: assumes spectral separation `δ` only between any
eigenvalue in `[ω - ε, ω + ε]` and all other eigenvalues of `A`. -/
theorem exists_eigenpair_norm_sub_le_of_local_gap {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent)
    (hsimp : ∀ μ : ℂ, Module.finrank ℂ (LinearMap.ker (A.smulSub μ)) ≤ 1) {ω ε δ : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ)
    (hgap : ∀ lam ∈ Set.Icc (ω - ε) (ω + ε), ∀ μ : ℝ,
      (lam : ℂ) ∈ A.spectrum → (μ : ℂ) ∈ A.spectrum → lam ≠ μ → δ ≤ |lam - μ|)
    {u : A.domain} (hu : ‖(u : H)‖ = 1) (hqu : ‖A u - (ω : ℂ) • (u : H)‖ ≤ ε) :
    ∃ (lam : ℝ) (e : A.domain),
      (lam : ℂ) ∈ A.spectrum ∧ ‖(e : H)‖ = 1 ∧ A e = (lam : ℂ) • (e : H) ∧
        |ω - lam| ≤ ε ∧ ‖(u : H) - (e : H)‖ ≤ 2 * ε / (δ - ε) := by
  classical
  obtain ⟨κ, b, eigval, hb⟩ :=
    hA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hcomp
  obtain ⟨lam₀, hlam₀_Icc, hlam₀_spec⟩ :=
    exists_mem_spectrum_Icc_of_norm_apply_sub_le hA hu hε hqu
  obtain ⟨k₀, rfl⟩ := exists_mem_eigenbasis_of_mem_spectrum hA hcomp b hb hlam₀_spec
  obtain ⟨hk₀, hbk₀⟩ := hb k₀
  have hωlam : |ω - eigval k₀| ≤ ε := by
    rw [abs_sub_comm, abs_sub_le_iff]
    exact ⟨by linarith [hlam₀_Icc.2], by linarith [hlam₀_Icc.1]⟩
  by_cases hhalf : δ / 2 ≤ ε
  · refine ⟨eigval k₀, ⟨b k₀, hk₀⟩, hlam₀_spec, b.orthonormal.norm_eq_one k₀, hbk₀, hωlam, ?_⟩
    have h2 : 2 ≤ 2 * ε / (δ - ε) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    calc ‖(u : H) - b k₀‖ ≤ ‖(u : H)‖ + ‖b k₀‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [hu, b.orthonormal.norm_eq_one k₀]
      _ ≤ 2 * ε / (δ - ε) := by linarith
  · push Not at hhalf
    have heig_uniq : ∀ k : κ, eigval k = eigval k₀ → k = k₀ := by
      intro k hk
      by_contra hne
      have hker0 : (⟨b k₀, hk₀⟩ : A.domain) ∈ LinearMap.ker (A.smulSub (eigval k₀ : ℂ)) := by
        rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, hbk₀, sub_self]
      obtain ⟨hkk, hbkk⟩ := hb k
      have hker1 : (⟨b k, hkk⟩ : A.domain) ∈ LinearMap.ker (A.smulSub (eigval k₀ : ℂ)) := by
        rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, hbkk, hk, sub_self]
      have hI_ne : (Complex.I - (eigval k₀ : ℂ))⁻¹ ≠ 0 := by
        refine inv_ne_zero (fun h ↦ ?_)
        have him := congrArg Complex.im h
        simp at him
      have hfin_eig : Module.Finite ℂ
          (Module.End.eigenspace (A.resolvent Complex.I : Module.End ℂ H)
            (Complex.I - (eigval k₀ : ℂ))⁻¹) :=
        ContinuousLinearMap.finite_dimensional_eigenspace
          (hcomp.isCompactOperator_resolvent hA.I_mem_resolventSet) _ hI_ne
      let toEig : LinearMap.ker (A.smulSub (eigval k₀ : ℂ)) →ₗ[ℂ]
          Module.End.eigenspace (A.resolvent Complex.I : Module.End ℂ H)
            (Complex.I - (eigval k₀ : ℂ))⁻¹ :=
        { toFun := fun x ↦ ⟨(x.1 : H), by
            rw [Module.End.mem_eigenspace_iff]
            have hAx : A x.1 = (eigval k₀ : ℂ) • (x.1 : H) := by
              have hx := x.2
              rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, sub_eq_zero] at hx
              exact hx.symm
            exact LinearPMap.resolvent_apply_of_apply_eq_smul hA.I_mem_resolventSet x.1 hAx⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have htoEig_inj : Function.Injective toEig := fun x y hxy ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : Module.End.eigenspace
          (A.resolvent Complex.I : Module.End ℂ H) (Complex.I - (eigval k₀ : ℂ))⁻¹ ↦
            (z : H)) hxy))
      have hfin_ker : Module.Finite ℂ (LinearMap.ker (A.smulSub (eigval k₀ : ℂ))) :=
        Module.Finite.of_injective toEig htoEig_inj
      have hle1 : Module.finrank ℂ (LinearMap.ker (A.smulSub (eigval k₀ : ℂ))) ≤ 1 :=
        hsimp (eigval k₀ : ℂ)
      rw [finrank_le_one_iff] at hle1
      obtain ⟨v, hv⟩ := hle1
      obtain ⟨c₀, hc₀⟩ := hv ⟨⟨b k₀, hk₀⟩, hker0⟩
      obtain ⟨c₁, hc₁⟩ := hv ⟨⟨b k, hkk⟩, hker1⟩
      have hb0 : c₀ • ((v : A.domain) : H) = b k₀ :=
        congrArg (fun z : LinearMap.ker (A.smulSub (eigval k₀ : ℂ)) ↦ ((z : A.domain) : H)) hc₀
      have hb1 : c₁ • ((v : A.domain) : H) = b k :=
        congrArg (fun z : LinearMap.ker (A.smulSub (eigval k₀ : ℂ)) ↦ ((z : A.domain) : H)) hc₁
      have hc0_ne : c₀ ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hb0
        exact b.orthonormal.ne_zero k₀ hb0.symm
      have hc1_ne : c₁ ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hb1
        exact b.orthonormal.ne_zero k hb1.symm
      have hdep : b k = (c₁ * c₀⁻¹) • b k₀ := by
        rw [← hb1, ← hb0, smul_smul, mul_assoc, inv_mul_cancel₀ hc0_ne, mul_one]
      have hzero : ⟪b k₀, b k⟫_ℂ = 0 := by
        rw [orthonormal_iff_ite.mp b.orthonormal k₀ k]
        simp [Ne.symm hne]
      rw [hdep, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal k₀ k₀] at hzero
      simp only [ite_true, mul_one] at hzero
      exact mul_ne_zero hc1_ne (inv_ne_zero hc0_ne) hzero
    have hlamk_spec : ∀ k : κ, (eigval k : ℂ) ∈ A.spectrum := by
      intro k
      by_contra hnot
      have hres : (eigval k : ℂ) ∈ A.resolventSet := not_not.mp ((A.mem_spectrum_iff _).not.mp hnot)
      obtain ⟨hk, hbk⟩ := hb k
      have hz := LinearPMap.eq_zero_of_apply_eq_smul hres ⟨b k, hk⟩ hbk
      exact b.orthonormal.ne_zero k (congrArg Subtype.val hz)
    have hsep : ∀ k : κ, k ≠ k₀ → δ - ε ≤ |ω - eigval k| := by
      intro k hk
      have hne_val : eigval k ≠ eigval k₀ := fun h ↦ hk (heig_uniq k h)
      have hdiff := hgap (eigval k₀) hlam₀_Icc (eigval k) hlam₀_spec (hlamk_spec k) hne_val.symm
      rw [abs_sub_comm (eigval k₀) (eigval k)] at hdiff
      have htri : |eigval k - eigval k₀| ≤ |ω - eigval k| + |ω - eigval k₀| := by
        calc |eigval k - eigval k₀| = |(eigval k - ω) + (ω - eigval k₀)| := by ring_nf
          _ ≤ |eigval k - ω| + |ω - eigval k₀| := abs_add_le _ _
          _ = |ω - eigval k| + |ω - eigval k₀| := by rw [abs_sub_comm (eigval k) ω]
      linarith
    set β : ℂ := ⟪b k₀, (u : H)⟫_ℂ
    set w : H := (u : H) - β • b k₀
    have hw_orth : ⟪b k₀, w⟫_ℂ = 0 := by
      simp [w, β, inner_sub_right, inner_smul_right, b.orthonormal.norm_eq_one k₀]
    have hw_coord : ∀ k : κ, k ≠ k₀ → ⟪b k, w⟫_ℂ = ⟪b k, (u : H)⟫_ℂ := fun k hk ↦ by
      dsimp only [w]
      rw [inner_sub_right, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal k k₀]
      simp [hk]
    have hw_sq_bound : ((δ - ε) * ‖w‖) ^ 2 ≤ ε ^ 2 := by
      rw [mul_pow, ← b.tsum_norm_sq_inner w, ← tsum_mul_left]
      have hsum_le : (∑' k : κ, (δ - ε) ^ 2 * ‖⟪b k, w⟫_ℂ‖ ^ 2) ≤
          ∑' k : κ, ‖⟪b k, (ω : ℂ) • (u : H) - A u⟫_ℂ‖ ^ 2 := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_)
          ((b.summable_norm_sq_inner w).mul_left ((δ - ε) ^ 2))
          (b.summable_norm_sq_inner ((ω : ℂ) • (u : H) - A u))
        by_cases hk : k = k₀
        · subst hk; simp [hw_orth]
        · rw [hw_coord k hk, inner_basis_smul_sub_apply hA b hb ω u k, norm_mul, mul_pow,
            Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by linarith) (hsep k hk) 2) (sq_nonneg _)
      have hrhs : ∑' k : κ, ‖⟪b k, (ω : ℂ) • (u : H) - A u⟫_ℂ‖ ^ 2 ≤ ε ^ 2 := by
        rw [b.tsum_norm_sq_inner, norm_sub_rev]
        exact pow_le_pow_left₀ (norm_nonneg _) hqu 2
      exact hsum_le.trans hrhs
    have hw_le : ‖w‖ ≤ ε / (δ - ε) := by
      rw [le_div_iff₀ (by linarith), mul_comm]
      exact (pow_le_pow_iff_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) hε.le
        two_ne_zero).mp hw_sq_bound
    have hw_lt_one : ‖w‖ < 1 := hw_le.trans_lt (by rw [div_lt_one (by linarith)]; linarith)
    have hpyth : ‖β‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
      have hnorm_sq : ‖(u : H)‖ ^ 2 = ‖β • b k₀‖ ^ 2 + ‖w‖ ^ 2 := by
        have hdecomp : (u : H) = β • b k₀ + w := by simp [w]
        have horth : ⟪β • b k₀, w⟫_ℂ = 0 := by simp [inner_smul_left, hw_orth]
        rw [hdecomp]
        simp only [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
      rw [hu, one_pow, norm_smul, b.orthonormal.norm_eq_one k₀, mul_one] at hnorm_sq
      exact hnorm_sq.symm
    have hβ_le : ‖β‖ ≤ 1 := by
      nlinarith [norm_nonneg β, sq_nonneg ‖w‖]
    have h1_sub_β : 1 - ‖β‖ ≤ ‖w‖ := by
      have hsq : (1 - ‖β‖) * (1 + ‖β‖) = ‖w‖ * ‖w‖ := by linarith [hpyth]
      have h1w : ‖w‖ * ‖w‖ ≤ 1 * ‖w‖ :=
        mul_le_mul_of_nonneg_right hw_lt_one.le (norm_nonneg w)
      have hle_pos : 1 ≤ 1 + ‖β‖ := by linarith [norm_nonneg β]
      nlinarith [norm_nonneg w]
    set θ : ℂ := if β = 0 then 1 else β / (‖β‖ : ℂ)
    have hθ_norm : ‖θ‖ = 1 := by
      by_cases hβ0 : β = 0
      · simp [θ, hβ0]
      · simp [θ, hβ0]
    have he_mem : θ • b k₀ ∈ A.domain := A.domain.smul_mem θ hk₀
    refine ⟨eigval k₀, ⟨θ • b k₀, he_mem⟩, hlam₀_spec, ?_, ?_, hωlam, ?_⟩
    · rw [norm_smul, hθ_norm, one_mul, b.orthonormal.norm_eq_one k₀]
    · change A (θ • ⟨b k₀, hk₀⟩) = (eigval k₀ : ℂ) • (θ • b k₀)
      rw [A.map_smul, hbk₀, smul_comm]
    · have hβ_eq : β = (‖β‖ : ℂ) * θ := by
        by_cases hβ0 : β = 0
        · simp [θ, hβ0]
        · have hne : (‖β‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hβ0)
          simp [θ, hβ0, mul_div_cancel₀ _ hne]
      have hdiff : (u : H) - θ • b k₀ = ((‖β‖ - 1 : ℝ) : ℂ) • (θ • b k₀) + w := by
        have h1 : (u : H) = β • b k₀ + w := by simp [w]
        rw [h1]
        nth_rw 1 [hβ_eq]
        rw [mul_smul, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
        abel
      rw [hdiff]
      calc ‖((‖β‖ - 1 : ℝ) : ℂ) • (θ • b k₀) + w‖
          ≤ ‖((‖β‖ - 1 : ℝ) : ℂ) • (θ • b k₀)‖ + ‖w‖ := norm_add_le _ _
        _ = (1 - ‖β‖) + ‖w‖ := by
            rw [norm_smul, norm_smul, hθ_norm, one_mul, b.orthonormal.norm_eq_one k₀, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
        _ ≤ ‖w‖ + ‖w‖ := add_le_add h1_sub_β le_rfl
        _ = 2 * ‖w‖ := by ring
        _ ≤ 2 * (ε / (δ - ε)) := by linarith
        _ = 2 * ε / (δ - ε) := by ring

/-- Let `A` be self-adjoint with compact resolvent and simple eigenvalues separated by at least
`δ > 0`. If `u ∈ D(A)` has norm `1` and `‖A u - ω • u‖ ≤ ε` with `0 < ε < δ`, then there exist
`lam ∈ A.spectrum` and a normalized eigenvector `e ∈ D(A)` for `lam` such that `|ω - lam| ≤ ε`
and `‖u - e‖ ≤ 2 * ε / (δ - ε)`. -/
theorem exists_eigenpair_norm_sub_le_of_norm_apply_sub_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent)
    (hsimp : ∀ μ : ℂ, Module.finrank ℂ (LinearMap.ker (A.smulSub μ)) ≤ 1) {δ : ℝ}
    (hgap : ∀ lam μ : ℝ, (lam : ℂ) ∈ A.spectrum → (μ : ℂ) ∈ A.spectrum → lam ≠ μ → δ ≤ |lam - μ|)
    {u : A.domain} (hu : ‖(u : H)‖ = 1) {ω ε : ℝ} (hε : 0 < ε) (hεδ : ε < δ)
    (hqu : ‖A u - (ω : ℂ) • (u : H)‖ ≤ ε) :
    ∃ (lam : ℝ) (e : A.domain),
      (lam : ℂ) ∈ A.spectrum ∧ ‖(e : H)‖ = 1 ∧ A e = (lam : ℂ) • (e : H) ∧
        |ω - lam| ≤ ε ∧ ‖(u : H) - (e : H)‖ ≤ 2 * ε / (δ - ε) :=
  exists_eigenpair_norm_sub_le_of_local_gap hA hcomp hsimp hε hεδ
    (fun lam _ μ hlam hμ hne ↦ hgap lam μ hlam hμ hne) hu hqu

end AppendixA

section Compactness

private lemma eLpNorm_two_rpow_two_eq_ofReal_integral {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume : Measure ℝ)) :
    eLpNorm g 2 (volume : Measure ℝ) ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x : ℝ, ‖g x‖ ^ 2 ∂volume) := by
  have h := hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  have hnn : 0 ≤ (∫ a : ℝ, ‖g a‖ ^ 2) ^ (2 : ℝ)⁻¹ :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _
  have hr := ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num : (0 : ℝ) ≤ 2)
  rw [h, hr]
  congr 1
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _), inv_mul_cancel₀ (by norm_num),
    Real.rpow_one]

/-- Fréchet–Kolmogorov–Riesz compactness criterion in $L^2(\mathbb{R}; \mathbb{C})$: a normalized
sequence in `Lp ℂ 2 (volume : Measure ℝ)` with uniform tail decay and uniform $L^2$ translation
modulus admits a norm-convergent subsequence in `Lp ℂ 2 volume`. -/
theorem exists_subseq_tendsto_of_unifTail_of_unifShift
    (f : ℕ → Lp ℂ 2 (volume : Measure ℝ)) (hnorm : ∀ p, ‖f p‖ = 1)
    (htail : ∃ ε₀ > 0, ∃ R : ℝ → ℝ, ∀ ε ∈ Set.Ioo 0 ε₀, 0 < R ε ∧
      ∀ p, ∫ x in {x : ℝ | R ε < |x|}, ‖(f p : ℝ → ℂ) x‖ ^ 2 ≤ ε)
    (hshift : ∃ α : ℝ → ℝ, Filter.Tendsto α (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ p : ℕ, ∀ y ∈ Set.Ioc (-1 : ℝ) 1, y ≠ 0 →
        ∫ x : ℝ, ‖(f p : ℝ → ℂ) (x + y) - (f p : ℝ → ℂ) x‖ ^ 2 ≤ α |y|) :
    ∃ (φ : ℕ → ℕ) (fLim : Lp ℂ 2 (volume : Measure ℝ)),
      StrictMono φ ∧ Filter.Tendsto (f ∘ φ) atTop (𝓝 fLim) := by
  have hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hbnd : ∀ g ∈ Set.range f, eLpNorm g 2 (volume : Measure ℝ) ≤ (1 : ℝ≥0∞) := by
    rintro g ⟨p, rfl⟩
    rw [← ENNReal.ofReal_one, ← hnorm p, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have htrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ g ∈ Set.range f, ∀ h : ℝ, ‖h‖ < δ →
      eLpNorm (fun x : ℝ ↦ g (x + h) - g x) 2 (volume : Measure ℝ) ≤ ε := by
    obtain ⟨α, hα_lim, hα⟩ := hshift
    intro ε hε
    by_cases hε_top : ε = ∞
    · subst hε_top
      exact ⟨1, one_pos, fun _ _ _ _ ↦ le_top⟩
    have hε_pos : 0 < ε.toReal ^ 2 := sq_pos_of_pos (ENNReal.toReal_pos hε.ne' hε_top)
    obtain ⟨δ₀, hδ₀, hδ₀_bound⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp hα_lim (ε.toReal ^ 2) hε_pos
    refine ⟨min 1 δ₀, lt_min one_pos hδ₀, ?_⟩
    rintro g ⟨p, rfl⟩ h hh
    rw [Real.norm_eq_abs] at hh
    have hh1 : |h| < 1 := hh.trans_le (min_le_left _ _)
    have hhδ : |h| < δ₀ := hh.trans_le (min_le_right _ _)
    by_cases hh0 : h = 0
    · subst hh0
      have h0 : (fun x : ℝ ↦ (f p : ℝ → ℂ) (x + 0) - (f p : ℝ → ℂ) x) = 0 := by
        ext x; simp
      rw [h0, eLpNorm_zero]
      exact bot_le
    · have hh_mem : h ∈ Set.Ioc (-1 : ℝ) 1 := by
        rw [abs_lt] at hh1
        exact ⟨hh1.1, hh1.2.le⟩
      have hα_le : α |h| < ε.toReal ^ 2 := by
        have hd := hδ₀_bound (abs_pos.mpr hh0) (by simpa [Real.dist_eq] using hhδ)
        rw [Real.dist_eq, sub_zero] at hd
        exact (le_abs_self (α |h|)).trans_lt hd
      have hsub_mem : MemLp (fun x : ℝ ↦ (f p : ℝ → ℂ) (x + h) - (f p : ℝ → ℂ) x) 2 volume :=
        ((Lp.memLp (f p)).comp_measurePreserving (measurePreserving_add_right volume h)).sub
          (Lp.memLp (f p))
      have hsq_le : eLpNorm (fun x : ℝ ↦ (f p : ℝ → ℂ) (x + h) - (f p : ℝ → ℂ) x)
          2 volume ^ (2 : ℝ) ≤ ε ^ (2 : ℝ) := by
        rw [eLpNorm_two_rpow_two_eq_ofReal_integral hsub_mem]
        have hε_sq : ε ^ (2 : ℝ) = ENNReal.ofReal (ε.toReal ^ 2) := by
          nth_rw 1 [← ENNReal.ofReal_toReal hε_top]
          rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), Real.rpow_two]
        rw [hε_sq]
        exact ENNReal.ofReal_le_ofReal ((hα p h hh_mem hh0).trans hα_le.le)
      exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hsq_le
  have htight : UnifTight (fun i : Set.range f ↦ ⇑(i : Lp ℂ 2 (volume : Measure ℝ)))
      2 (volume : Measure ℝ) := by
    obtain ⟨ε₀, hε₀, R, hR⟩ := htail
    intro η hη
    by_cases hη_top : η = ∞
    · refine ⟨∅, by simp, fun i ↦ ?_⟩
      simp [hη_top]
    have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    set ε₁ : ℝ := min (ε₀ / 2) (η.toReal ^ 2)
    have hε₁_mem : ε₁ ∈ Set.Ioo 0 ε₀ :=
      ⟨lt_min (half_pos hε₀) (sq_pos_of_pos hη_pos),
        (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩
    obtain ⟨_, hRbound⟩ := hR ε₁ hε₁_mem
    refine ⟨Metric.closedBall (0 : ℝ) (R ε₁), measure_closedBall_lt_top.ne, fun i ↦ ?_⟩
    obtain ⟨p, hp_eq⟩ := i.2
    have hi_eq : (i : Lp ℂ 2 (volume : Measure ℝ)) = f p := hp_eq.symm
    change eLpNorm ((Metric.closedBall (0 : ℝ) (R ε₁))ᶜ.indicator
      ⇑(i : Lp ℂ 2 (volume : Measure ℝ))) 2 volume ≤ η
    rw [hi_eq]
    have hcompl : (Metric.closedBall (0 : ℝ) (R ε₁))ᶜ = {x : ℝ | R ε₁ < |x|} := by
      ext x; simp
    rw [hcompl]
    have hmeas_lt : MeasurableSet {x : ℝ | R ε₁ < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hind_mem : MemLp ({x : ℝ | R ε₁ < |x|}.indicator ⇑(f p)) 2 volume :=
      (Lp.memLp (f p)).indicator hmeas_lt.nullMeasurableSet
    have hsq_le : eLpNorm ({x : ℝ | R ε₁ < |x|}.indicator ⇑(f p)) 2 volume ^ (2 : ℝ) ≤
        η ^ (2 : ℝ) := by
      rw [eLpNorm_two_rpow_two_eq_ofReal_integral hind_mem]
      have hsq_ind : (fun x : ℝ ↦ ‖({x : ℝ | R ε₁ < |x|}.indicator ⇑(f p)) x‖ ^ 2) =
          {x : ℝ | R ε₁ < |x|}.indicator (fun x ↦ ‖(f p : ℝ → ℂ) x‖ ^ 2) := by
        ext x; by_cases hx : x ∈ {x : ℝ | R ε₁ < |x|} <;> simp [hx]
      have hint_eq : ∫ x : ℝ, ‖({x : ℝ | R ε₁ < |x|}.indicator ⇑(f p)) x‖ ^ 2 ∂volume =
          ∫ x in {x : ℝ | R ε₁ < |x|}, ‖(f p : ℝ → ℂ) x‖ ^ 2 := by
        rw [hsq_ind, integral_indicator hmeas_lt]
      rw [hint_eq]
      have hη_sq : η ^ (2 : ℝ) = ENNReal.ofReal (η.toReal ^ 2) := by
        nth_rw 1 [← ENNReal.ofReal_toReal hη_top]
        rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), Real.rpow_two]
      rw [hη_sq]
      exact ENNReal.ofReal_le_ofReal ((hRbound p).trans (min_le_right _ _))
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hsq_le
  have hcomp : IsCompact (closure (Set.range f)) :=
    TauCeti.isCompact_closure_of_comp_add_sub_of_unifTight hp (by simp) hbnd htrans htight
  obtain ⟨fLim, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (fun p ↦ subset_closure ⟨p, rfl⟩)
  exact ⟨φ, fLim, hφ, hlim⟩

end Compactness

end Papers.arxiv_2204_10748

end
