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

public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2204_10748.DiscreteDirichlet
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
public import TauCeti.LinearAlgebra.LinearPMap.SmulSub

import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Discrete Spectrum, Simple Eigenbasis, and Weighted Space $\ell^2(\pi^{(K)})$

This module formalizes the spectral theory of the discrete Jacobi operator $\mathcal{L}_K$ on
$\ell^2(\mathbb{Z}_{>0}; \mathbb{C})$ and the unitarily equivalent birth-and-death generator $L_K$
on the weighted space $\ell^2(\pi^{(K)})$ from Sections 1.3 and 3.1 of Chazottes–Collet–Méléard
(`arXiv:2204.10748`):

* Compact resolvent of `BirthDeathRates.calLK` via finite-rank coordinate truncations controlled by
  the domain-wide shifted potential energy bound and linear potential growth;
* Simplicity of all eigenspaces (`calLK_eigenspace_finrank_le_one`), strict negativity of all
  eigenvalues (`calLK_eigenvalue_lt_zero`), and canonical real normalization of eigenvectors
  (`calLK_conj_eigenvector`);
* Strictly increasing unbounded positive eigenvalue sequence `BirthDeathRates.rhoSeq`, canonical
  real orthonormal eigenbasis `BirthDeathRates.phiVec` / `BirthDeathRates.phiBasis`, unitary
  diagonalization `calLK_eq_unitaryConj_lpDiagonalOp`, and exact spectrum `calLK_spectrum_eq`;
* Unitary equivalence `BirthDeathRates.piSqrtEquiv` between `l2Seq` and
  `Lp ℂ 2 (R.piMeasure K)`, canonical pointwise evaluation `BirthDeathRates.toFunPi`, weighted
  operator `BirthDeathRates.opLK` ($L_K$), its eigenbasis `BirthDeathRates.psiVec` /
  `BirthDeathRates.psiBasis`, and the constant-one vector `BirthDeathRates.constOnePi`.

## Main declarations

* `Papers.«arxiv-2204.10748».BirthDeathRates.hasCompactResolvent_calLK`: compact resolvent.
* `Papers.«arxiv-2204.10748».BirthDeathRates.eigenvector_eq_zero_of_apply_one_eq_zero`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.calLK_eigenspace_finrank_le_one`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.calLK_eigenvalue_lt_zero`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.calLK_conj_eigenvector`: simplicity, strict
  negativity, and real-valuedness of eigenvectors.
* `Papers.«arxiv-2204.10748».BirthDeathRates.rhoSeq`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.phiVec`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.phiBasis`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.calLK_eq_unitaryConj_lpDiagonalOp`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.calLK_spectrum_eq`: ordered discrete spectrum and
  canonical real orthonormal eigenbasis of $\mathcal{L}_K$.
* `Papers.«arxiv-2204.10748».BirthDeathRates.ae_piMeasure_iff_forall`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.piSqrtEquiv`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.toFunPi`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.opLK`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.psiVec`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.psiBasis`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.constOnePi`: weighted space $\ell^2(\pi^{(K)})$,
  conjugated operator $L_K$, weighted eigenbasis, and constant-one vector.

## Source correspondence

* Section 1.3 (`\label{def-eigen-LK}`, lines 282–304) and Section 3.1 (lines 518–541):
  `BirthDeathRates.hasCompactResolvent_calLK`, `BirthDeathRates.rhoSeq`,
  `BirthDeathRates.phiVec`, `BirthDeathRates.phiBasis`, `BirthDeathRates.piSqrtEquiv`,
  `BirthDeathRates.opLK`, `BirthDeathRates.psiVec`, `BirthDeathRates.psiBasis`,
  `BirthDeathRates.constOnePi`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace LinearPMap NNReal
open scoped Papers.arxiv_2204_10748

namespace Papers.arxiv_2204_10748

section LocalHelpers

private def pnatOfNatS (k : ℕ) : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
private lemma pnatOfNatS_zero : pnatOfNatS 0 = 1 := rfl
private lemma pnatOfNatS_succ (k : ℕ) : pnatOfNatS (k + 1) = pnatOfNatS k + 1 := PNat.eq rfl
private lemma one_lt_pnatOfNatS_succ (k : ℕ) : (1 : ℕ+) < pnatOfNatS (k + 1) := by
  change 1 < k + 2; omega

private lemma pnatOfNatS_succ_sub_one (k : ℕ) : pnatOfNatS (k + 1) - 1 = pnatOfNatS k := by
  apply PNat.eq; simp only [PNat.sub_coe, one_lt_pnatOfNatS_succ k, ↓reduceIte]
  change (k + 2) - 1 = k + 1; omega

private lemma memℓp_two_iff_summable_norm_sqS {f : ℕ+ → ℂ} :
    Memℓp f 2 ↔ Summable (fun n : ℕ+ ↦ ‖f n‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma l2Seq_norm_sq_eq_tsum (v : l2Seq) : ‖v‖ ^ 2 = ∑' n : ℕ+, ‖v n‖ ^ 2 := by
  have h := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v).tsum_eq
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h.symm

private lemma mem_image_pnatOfNatS_range_iff (N : ℕ) (n : ℕ+) :
    n ∈ (Finset.range N).image pnatOfNatS ↔ (n : ℕ) ≤ N := by
  rw [Finset.mem_image]; constructor
  · rintro ⟨k, hk, rfl⟩; rw [Finset.mem_range] at hk; change k + 1 ≤ N; omega
  · intro hn; exact ⟨(n : ℕ) - 1, Finset.mem_range.mpr (by have := n.pos; omega),
      PNat.eq (by change ((n : ℕ) - 1) + 1 = (n : ℕ); exact Nat.sub_add_cancel n.pos)⟩

end LocalHelpers

namespace BirthDeathRates

variable (R : BirthDeathRates)

/-! ### 1. Compact Resolvent of `calLK` -/

section CompactResolvent

/-- **Compact resolvent of $\mathcal{L}_K$.** The self-adjoint closure `R.calLK K` has compact
resolvent on $\ell^2(\mathbb{Z}_{>0}; \mathbb{C})$. -/
theorem hasCompactResolvent_calLK (K : ℕ+) : (R.calLK K).HasCompactResolvent := by
  have hsa : IsSelfAdjoint (R.calLK K) := R.isSelfAdjoint_calLK K
  have hI : Complex.I ∈ (R.calLK K).resolventSet := hsa.I_mem_resolventSet
  rw [hsa.hasCompactResolvent_iff_isCompactOperator_resolvent (z := Complex.I) (by simp)]
  let R_I : l2Seq →L[ℂ] l2Seq := (R.calLK K).resolvent Complex.I
  obtain ⟨ξ, hξ, hV_neg⟩ := R.exists_potentialV_ge_neg
  obtain ⟨xTilde, _, hV_lin⟩ := R.exists_potentialV_ge_linear
  let c : ℝ := derivWithin R.d (Set.Ici 0) 0 / 2
  have hc_pos : 0 < c := half_pos R.derivWithin_d_zero_pos
  have hnorm_RI : ‖R_I‖ ≤ 1 := by
    simpa [R_I] using hsa.norm_resolvent_le (z := Complex.I) (by simp)
  have hpot_bound : ∀ w : l2Seq,
      Summable (fun n : ℕ+ ↦ (R.potentialV K n + ξ) * ‖R_I w n‖ ^ 2) ∧
        ∑' n : ℕ+, (R.potentialV K n + ξ) * ‖R_I w n‖ ^ 2 ≤ (2 + ξ) * ‖w‖ ^ 2 := by
    intro w
    let v : (R.calLK K).domain := ⟨R_I w, LinearPMap.resolvent_mem_domain hI w⟩
    obtain ⟨hsum, hle⟩ := R.summable_and_tsum_potentialV_add_mul_norm_sq_le K (hV_neg K) v
    refine ⟨hsum, hle.trans ?_⟩
    have hv_le : ‖(v : l2Seq)‖ ≤ ‖w‖ :=
      (R_I.le_opNorm w).trans (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hnorm_RI (norm_nonneg w))
    have hLv_le : ‖R.calLK K v‖ ≤ 2 * ‖w‖ := by
      rw [show R.calLK K v = Complex.I • (v : l2Seq) - w from LinearPMap.apply_resolvent hI w]
      have h1 : ‖Complex.I • (v : l2Seq) - w‖ ≤ ‖(v : l2Seq)‖ + ‖w‖ := by
        simpa only [norm_smul, Complex.norm_I, one_mul] using
          norm_sub_le (Complex.I • (v : l2Seq)) w
      linarith
    have hinner : (-⟪(v : l2Seq), R.calLK K v⟫_ℂ).re ≤ 2 * ‖w‖ ^ 2 := by
      calc (-⟪(v : l2Seq), R.calLK K v⟫_ℂ).re
          ≤ ‖⟪(v : l2Seq), R.calLK K v⟫_ℂ‖ :=
            (Complex.neg_re _ ▸ neg_le_abs _).trans (Complex.abs_re_le_norm _)
        _ ≤ ‖(v : l2Seq)‖ * ‖R.calLK K v‖ := norm_inner_le_norm _ _
        _ ≤ ‖w‖ * (2 * ‖w‖) := mul_le_mul hv_le hLv_le (norm_nonneg _) (norm_nonneg _)
        _ = 2 * ‖w‖ ^ 2 := by ring
    have hv_sq : ‖(v : l2Seq)‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le 2
    nlinarith [hξ]
  let P : ℕ → l2Seq →L[ℂ] l2Seq := fun N ↦
    lp.diagonalTruncation (p := 2) (1 : lp (fun _ : ℕ+ ↦ ℂ) ⊤) ((Finset.range N).image pnatOfNatS)
  let T : ℕ → l2Seq →L[ℂ] l2Seq := fun N ↦ (P N).comp R_I
  have hT_comp : ∀ N : ℕ, IsCompactOperator (T N) := fun N ↦ by
    have hfin : Module.Finite ℂ (LinearMap.range (P N).toLinearMap) :=
      Module.rank_lt_aleph0_iff.mp
        ((lp.rank_diagonalTruncation_le (p := 2) (1 : lp (fun _ : ℕ+ ↦ ℂ) ⊤)
          ((Finset.range N).image pnatOfNatS)).trans_lt Cardinal.natCast_lt_aleph0)
    exact (LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hfin)).comp_clm R_I
  let N₀ : ℕ := Nat.ceil (xTilde * (K : ℝ))
  have htail_norm : ∀ N : ℕ, N₀ ≤ N →
      ‖T N - R_I‖ ≤ Real.sqrt ((2 + ξ) / (c * ((N + 1 : ℕ) : ℝ))) := by
    intro N hN
    rw [norm_sub_rev]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦ ?_
    obtain ⟨hsumV, htsumV⟩ := hpot_bound w
    have hden_pos : 0 < c * ((N + 1 : ℕ) : ℝ) := mul_pos hc_pos (Nat.cast_pos.mpr (Nat.succ_pos N))
    have hsum_diff : Summable (fun n : ℕ+ ↦ ‖((R_I - T N) w) n‖ ^ 2) :=
      memℓp_two_iff_summable_norm_sqS.mp (lp.memℓp ((R_I - T N) w))
    have hpt : ∀ n : ℕ+,
        c * ((N + 1 : ℕ) : ℝ) * ‖((R_I - T N) w) n‖ ^ 2 ≤
          (R.potentialV K n + ξ) * ‖R_I w n‖ ^ 2 := fun n ↦ by
      have hcoord : ((R_I - T N) w) n =
          if n ∈ (Finset.range N).image pnatOfNatS then 0 else R_I w n := by
        simp only [sub_apply, ContinuousLinearMap.comp_apply, lp.coeFn_sub, Pi.sub_apply, T, P,
          lp.diagonalTruncation_apply]
        split_ifs <;> simp
      rw [hcoord]
      by_cases hmem : n ∈ (Finset.range N).image pnatOfNatS
      · simp only [hmem, ↓reduceIte, norm_zero, zero_pow two_ne_zero, mul_zero]
        exact mul_nonneg (by linarith [hV_neg K n]) (sq_nonneg _)
      · simp only [hmem, ↓reduceIte]
        have hgt : N + 1 ≤ (n : ℕ) := by
          have := (mem_image_pnatOfNatS_range_iff N n).not.mp hmem; omega
        have hge_xTilde : xTilde * (K : ℝ) ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (by omega : N₀ ≤ (n : ℕ)))
        have hlin : c * (n : ℝ) ≤ R.potentialV K n := (hV_lin K n hge_xTilde).2
        have h1 : c * ((N + 1 : ℕ) : ℝ) ≤ c * (n : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hgt) hc_pos.le
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have htsum_le : c * ((N + 1 : ℕ) : ℝ) * ‖(R_I - T N) w‖ ^ 2 ≤ (2 + ξ) * ‖w‖ ^ 2 := by
      rw [l2Seq_norm_sq_eq_tsum, ← tsum_mul_left]
      exact ((hsum_diff.mul_left _).tsum_le_tsum hpt hsumV).trans htsumV
    have hsq : ‖(R_I - T N) w‖ ^ 2 ≤
        (Real.sqrt ((2 + ξ) / (c * ((N + 1 : ℕ) : ℝ))) * ‖w‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hden_pos.le), div_mul_eq_mul_div,
        le_div_iff₀ hden_pos]
      linarith
    nlinarith [norm_nonneg ((R_I - T N) w),
      mul_nonneg (Real.sqrt_nonneg ((2 + ξ) / (c * ((N + 1 : ℕ) : ℝ)))) (norm_nonneg w)]
  have hT_tend : Tendsto T atTop (𝓝 R_I) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hden : Tendsto (fun N : ℕ ↦ c * ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop hc_pos
    have hdiv : Tendsto (fun N : ℕ ↦ (2 + ξ) / (c * ((N + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    have hlim : Tendsto (fun N : ℕ ↦ Real.sqrt ((2 + ξ) / (c * ((N + 1 : ℕ) : ℝ))))
        atTop (𝓝 0) :=
      Real.sqrt_zero ▸ (Real.continuous_sqrt.tendsto 0).comp hdiv
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop N₀).mono htail_norm) hlim
  exact isCompactOperator_of_tendsto hT_tend (Eventually.of_forall hT_comp)

end CompactResolvent

/-! ### 2. Simplicity, Strict Negativity, and Real-Valuedness of Eigenvectors -/

section SimplicityAndPositivity

private lemma formalLK_eq_mul_imp_zero_of_one_eq_zero (K : ℕ+) {μ : ℂ} {f : ℕ+ → ℂ}
    (hf : ∀ n : ℕ+, R.formalLK K f n = μ * f n) (hf1 : f 1 = 0) : ∀ n : ℕ+, f n = 0 := by
  have hind : ∀ k : ℕ, f (pnatOfNatS k) = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      cases k with
      | zero => simpa only [pnatOfNatS_zero] using hf1
      | succ m =>
        have hstep := hf (pnatOfNatS m)
        cases m with
        | zero =>
          simp only [pnatOfNatS_zero, R.formalLK_one, hf1, mul_zero, sub_zero] at hstep
          have h2 : pnatOfNatS 1 = 2 := rfl
          rw [h2]
          exact (mul_eq_zero.mp hstep).resolve_left (Complex.ofReal_ne_zero.mpr
            (Real.sqrt_pos.mpr (mul_pos (R.lambdaRate_pos K 1) (R.muRate_pos K 2))).ne')
        | succ j =>
          rw [R.formalLK_of_one_lt K _ (one_lt_pnatOfNatS_succ j), pnatOfNatS_succ_sub_one,
            ← pnatOfNatS_succ, ih j (by omega), ih (j + 1) (by omega)] at hstep
          simp only [mul_zero, add_zero, sub_zero] at hstep
          exact (mul_eq_zero.mp hstep).resolve_left (Complex.ofReal_ne_zero.mpr
            (Real.sqrt_pos.mpr (mul_pos (R.lambdaRate_pos K _) (R.muRate_pos K _))).ne')
  intro n
  have hpn : pnatOfNatS ((n : ℕ) - 1) = n :=
    PNat.eq (by change ((n : ℕ) - 1) + 1 = (n : ℕ); exact Nat.sub_add_cancel n.pos)
  exact hpn ▸ hind ((n : ℕ) - 1)

/-- Any eigenvector of `R.calLK K` vanishing at $n = 1$ vanishes identically. -/
theorem eigenvector_eq_zero_of_apply_one_eq_zero (K : ℕ+) {μ : ℂ} {v : (R.calLK K).domain}
    (hv : R.calLK K v = μ • (v : l2Seq)) (hv1 : (v : l2Seq) 1 = 0) : (v : l2Seq) = 0 := by
  ext n
  exact R.formalLK_eq_mul_imp_zero_of_one_eq_zero K
    (fun m ↦ by
      have hm := congrArg (fun u : l2Seq ↦ u m) hv
      simpa only [R.calLK_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using hm)
    hv1 n

/-- Every eigenspace of `R.calLK K` has complex dimension at most $1$ (simplicity of all
eigenvalues). -/
theorem calLK_eigenspace_finrank_le_one (K : ℕ+) (μ : ℂ) :
    Module.finrank ℂ (LinearMap.ker ((R.calLK K).smulSub μ)) ≤ 1 := by
  let ev1 : LinearMap.ker ((R.calLK K).smulSub μ) →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ (x.1 : l2Seq) 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective ev1 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have heig : R.calLK K x.1 = μ • (x.1 : l2Seq) :=
      (sub_eq_zero.mp
        (by simpa only [LinearPMap.smulSub_apply] using LinearMap.mem_ker.mp x.2)).symm
    exact Subtype.ext (Subtype.ext (R.eigenvector_eq_zero_of_apply_one_eq_zero K heig hx))
  have : FiniteDimensional ℂ (LinearMap.ker ((R.calLK K).smulSub μ)) :=
    Module.Finite.of_injective ev1 hinj
  simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hinj

private lemma eq_smul_of_calLK_eq_smul (K : ℕ+) {μ : ℂ} {u v : (R.calLK K).domain}
    (hu : R.calLK K u = μ • (u : l2Seq)) (hv : R.calLK K v = μ • (v : l2Seq))
    (hv0 : (v : l2Seq) ≠ 0) : ∃ c : ℂ, (u : l2Seq) = c • (v : l2Seq) := by
  have hv1 : (v : l2Seq) 1 ≠ 0 := fun h1 ↦
    hv0 (R.eigenvector_eq_zero_of_apply_one_eq_zero K hv h1)
  let c : ℂ := (u : l2Seq) 1 / (v : l2Seq) 1
  refine ⟨c, ?_⟩
  let w : (R.calLK K).domain := u - c • v
  have hw_eig : R.calLK K w = μ • (w : l2Seq) := by
    change (R.calLK K).toFun (u - c • v) = μ • ((u : l2Seq) - c • (v : l2Seq))
    rw [map_sub, map_smul, LinearPMap.toFun_eq_coe, LinearPMap.toFun_eq_coe, hu, hv, smul_sub,
      smul_comm]
  have hw1 : (w : l2Seq) 1 = 0 := by
    change (u : l2Seq) 1 - c * (v : l2Seq) 1 = 0
    simp [c, div_mul_cancel₀ _ hv1]
  exact sub_eq_zero.mp (R.eigenvector_eq_zero_of_apply_one_eq_zero K hw_eig hw1)

private lemma norm_one_sq_div_piWeight_le_neg_re_inner (K : ℕ+) (v : (R.calLK K).domain) :
    ‖(v : l2Seq) 1‖ ^ 2 / R.piWeight K 1 ≤ (-⟪(v : l2Seq), R.calLK K v⟫_ℂ).re := by
  have hcl : (R.calLKCore K).IsClosable := (R.calLKCore_isEssentiallySelfAdjoint K).isClosable
  have hv_mem : ((v : l2Seq), R.calLK K v) ∈
      _root_.closure ((R.calLKCore K).graph : Set (l2Seq × l2Seq)) := by
    rw [← Submodule.topologicalClosure_coe, hcl.graph_closure_eq_closure_graph, ← R.calLK_def K]
    exact (R.calLK K).mem_graph v
  obtain ⟨p, hp_mem, hp_tend⟩ := mem_closure_iff_seq_limit.mp hv_mem
  have hdom_seq : ∀ m : ℕ, ∃ u : (R.calLKCore K).domain,
      (u : l2Seq) = (p m).1 ∧ R.calLKCore K u = (p m).2 := fun m ↦
    (R.calLKCore K).mem_graph_iff.mp (hp_mem m)
  choose u hu1 hu2 using hdom_seq
  have hu_tend : Tendsto (fun m : ℕ ↦ (u m : l2Seq)) atTop (𝓝 (v : l2Seq)) :=
    (continuous_fst.continuousAt.tendsto.comp hp_tend).congr fun m ↦ (hu1 m).symm
  have hLu_tend : Tendsto (fun m : ℕ ↦ R.calLKCore K (u m)) atTop (𝓝 (R.calLK K v)) :=
    (continuous_snd.continuousAt.tendsto.comp hp_tend).congr fun m ↦ (hu2 m).symm
  have hseq : ∀ m : ℕ,
      ‖(u m : l2Seq) 1‖ ^ 2 / R.piWeight K 1 ≤ (-⟪(u m : l2Seq), R.calLKCore K (u m)⟫_ℂ).re := by
    intro m
    rw [R.neg_inner_calLKCore_eq_weighted_dirichlet K (u m), Complex.ofReal_re]
    have htsum_nn : 0 ≤ ∑' n : ℕ+, R.lambdaRate K n * R.piWeight K n *
        ‖(u m : l2Seq) (n + 1) / (Real.sqrt (R.piWeight K (n + 1)) : ℂ) -
          (u m : l2Seq) n / (Real.sqrt (R.piWeight K n) : ℂ)‖ ^ 2 :=
      tsum_nonneg fun n ↦
        mul_nonneg (mul_pos (R.lambdaRate_pos K n) (R.piWeight_pos K n)).le (sq_nonneg _)
    have hterm : ‖(u m : l2Seq) 1 / (Real.sqrt (R.piWeight K 1) : ℂ)‖ ^ 2 =
        ‖(u m : l2Seq) 1‖ ^ 2 / R.piWeight K 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
        Real.sq_sqrt (R.piWeight_pos K 1).le]
    linarith
  have hcoord : Tendsto (fun m : ℕ ↦ (u m : l2Seq) 1) atTop (𝓝 ((v : l2Seq) 1)) :=
    ((lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 (1 : ℕ+)).continuous.tendsto (v : l2Seq)).comp hu_tend
  have hL_lim : Tendsto (fun m : ℕ ↦ ‖(u m : l2Seq) 1‖ ^ 2 / R.piWeight K 1)
      atTop (𝓝 (‖(v : l2Seq) 1‖ ^ 2 / R.piWeight K 1)) :=
    ((hcoord.norm).pow 2).div_const _
  have hR_lim : Tendsto (fun m : ℕ ↦ (-⟪(u m : l2Seq), R.calLKCore K (u m)⟫_ℂ).re)
      atTop (𝓝 (-⟪(v : l2Seq), R.calLK K v⟫_ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp ((hu_tend.inner hLu_tend).neg)
  exact le_of_tendsto_of_tendsto hL_lim hR_lim (Eventually.of_forall hseq)

/-- Every real eigenvalue `μ` of `R.calLK K` is strictly negative (`μ < 0`). -/
theorem calLK_eigenvalue_lt_zero (K : ℕ+) {μ : ℝ} {v : (R.calLK K).domain}
    (hv0 : (v : l2Seq) ≠ 0) (hv : R.calLK K v = (μ : ℂ) • (v : l2Seq)) : μ < 0 := by
  have hge := R.norm_one_sq_div_piWeight_le_neg_re_inner K v
  have hv1 : (v : l2Seq) 1 ≠ 0 := fun h1 ↦
    hv0 (R.eigenvector_eq_zero_of_apply_one_eq_zero K hv h1)
  have hre : (-⟪(v : l2Seq), R.calLK K v⟫_ℂ).re = -μ * ‖(v : l2Seq)‖ ^ 2 := by
    rw [hv, inner_smul_right, Complex.neg_re, Complex.re_ofReal_mul]
    have hself : (⟪(v : l2Seq), (v : l2Seq)⟫_ℂ).re = ‖(v : l2Seq)‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (v : l2Seq)).symm
    rw [hself]; ring
  have hpos1 : 0 < ‖(v : l2Seq) 1‖ ^ 2 / R.piWeight K 1 :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr hv1)) (R.piWeight_pos K 1)
  have hnorm_pos : 0 < ‖(v : l2Seq)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
  nlinarith

/-- Scaling a normalized eigenvector `v` of `R.calLK K` for a real eigenvalue `μ` by
`star ((v : l2Seq) 1) / (‖(v : l2Seq) 1‖ : ℂ)` produces a real-valued normalized eigenvector with
strictly positive first coordinate. -/
theorem calLK_conj_eigenvector (K : ℕ+) {μ : ℝ} {v : (R.calLK K).domain}
    (hnorm : ‖(v : l2Seq)‖ = 1) (hv : R.calLK K v = (μ : ℂ) • (v : l2Seq)) :
    let c : ℂ := star ((v : l2Seq) 1) / (‖(v : l2Seq) 1‖ : ℂ)
    let w : l2Seq := c • (v : l2Seq)
    ∃ hw : w ∈ (R.calLK K).domain,
      R.calLK K ⟨w, hw⟩ = (μ : ℂ) • w ∧
      ‖w‖ = 1 ∧
      (∀ n : ℕ+, (w n).im = 0) ∧
      0 < (w 1).re := by
  intro c w
  have hv0 : (v : l2Seq) ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hv1 : (v : l2Seq) 1 ≠ 0 := fun h1 ↦
    hv0 (R.eigenvector_eq_zero_of_apply_one_eq_zero K hv h1)
  have hv1_norm_pos : 0 < ‖(v : l2Seq) 1‖ := norm_pos_iff.mpr hv1
  have hc_norm : ‖c‖ = 1 := by
    dsimp only [c]
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hv1_norm_pos.le,
      div_self hv1_norm_pos.ne']
  have hw_dom : w ∈ (R.calLK K).domain := (R.calLK K).domain.smul_mem c v.2
  have hw_eig : R.calLK K ⟨w, hw_dom⟩ = (μ : ℂ) • w := by
    change (R.calLK K).toFun (c • v) = (μ : ℂ) • (c • (v : l2Seq))
    rw [map_smul, LinearPMap.toFun_eq_coe, hv, smul_comm]
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]; rw [norm_smul, hc_norm, hnorm, one_mul]
  have hw1_eq : w 1 = (‖(v : l2Seq) 1‖ : ℂ) := by
    dsimp only [w, c]
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, Complex.star_def,
      mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hv1_norm_pos.ne')]
  have hw_real : ∀ n : ℕ+, (w n).im = 0 := by
    have hdiff : ∀ n : ℕ+, w n - starRingEnd ℂ (w n) = 0 := by
      refine R.formalLK_eq_mul_imp_zero_of_one_eq_zero K (μ := (μ : ℂ)) (fun n ↦ ?_) ?_
      · have hpt : ∀ m : ℕ+, R.formalLK K (fun k ↦ w k) m = (μ : ℂ) * w m := fun m ↦ by
          have hm := congrArg (fun u : l2Seq ↦ u m) hw_eig
          simpa only [R.calLK_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using hm
        have hsub_fun : (fun m ↦ w m - starRingEnd ℂ (w m)) =
            (fun m ↦ w m) + (-1 : ℂ) • (fun m ↦ starRingEnd ℂ (w m)) := by
          funext m; simp [sub_eq_add_neg]
        rw [hsub_fun, R.formalLK_add, R.formalLK_smul, R.formalLK_conj, hpt n, map_mul,
          Complex.conj_ofReal]
        ring
      · rw [hw1_eq, Complex.conj_ofReal, sub_self]
    intro n
    exact Complex.conj_eq_iff_im.mp (sub_eq_zero.mp (hdiff n)).symm
  refine ⟨hw_dom, hw_eig, hw_norm, hw_real, ?_⟩
  rw [hw1_eq, Complex.ofReal_re]
  exact hv1_norm_pos

end SimplicityAndPositivity

/-! ### 3. Ordered Eigenvalue Sequence `rhoSeq` and Canonical Real Eigenbasis `phiBasis` -/

section EigenbasisAndSpectrum

private def negEigSet (K : ℕ+) : Set ℝ :=
  {ρ : ℝ | ∃ v : (R.calLK K).domain, (v : l2Seq) ≠ 0 ∧ R.calLK K v = (-ρ : ℂ) • (v : l2Seq)}

private lemma pos_of_mem_negEigSet (K : ℕ+) {ρ : ℝ} (hρ : ρ ∈ R.negEigSet K) : 0 < ρ := by
  obtain ⟨v, hv0, hv⟩ := hρ
  have hlt :=
    R.calLK_eigenvalue_lt_zero K (μ := -ρ) hv0 (by simpa only [Complex.ofReal_neg] using hv)
  linarith

private lemma inner_eq_zero_of_calLK_eigenvectors_ne (K : ℕ+) {ρ₁ ρ₂ : ℝ} (hne : ρ₁ ≠ ρ₂)
    {u v : (R.calLK K).domain} (hu : R.calLK K u = (-(ρ₁ : ℂ)) • (u : l2Seq))
    (hv : R.calLK K v = (-(ρ₂ : ℂ)) • (v : l2Seq)) : ⟪(u : l2Seq), (v : l2Seq)⟫_ℂ = 0 := by
  have hsym := (R.isSelfAdjoint_calLK K).isFormalAdjoint u v
  rw [hu, hv, inner_smul_left, inner_smul_right, map_neg, Complex.conj_ofReal] at hsym
  have hne' : (-(ρ₁ : ℂ)) - (-(ρ₂ : ℂ)) ≠ 0 := fun h0 ↦ hne <| by
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  exact (mul_eq_zero.mp (by linear_combination hsym)).resolve_left hne'

private lemma exists_unit_eigenvector_of_mem_negEigSet (K : ℕ+) {ρ : ℝ} (hρ : ρ ∈ R.negEigSet K) :
    ∃ u : (R.calLK K).domain, ‖(u : l2Seq)‖ = 1 ∧ R.calLK K u = (-(ρ : ℂ)) • (u : l2Seq) := by
  obtain ⟨v, hv0, hv⟩ := hρ
  refine ⟨((‖(v : l2Seq)‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_⟩
  · change ‖((‖(v : l2Seq)‖⁻¹ : ℝ) : ℂ) • (v : l2Seq)‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  · change (R.calLK K).toFun (((‖(v : l2Seq)‖⁻¹ : ℝ) : ℂ) • v) =
      (-(ρ : ℂ)) • (((‖(v : l2Seq)‖⁻¹ : ℝ) : ℂ) • (v : l2Seq))
    rw [map_smul, LinearPMap.toFun_eq_coe, hv, smul_comm]

private lemma negEigSet_infinite (K : ℕ+) : (R.negEigSet K).Infinite := by
  obtain ⟨κ, b, lam, hb⟩ :=
    (R.isSelfAdjoint_calLK K).exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent
      (R.hasCompactResolvent_calLK K)
  have hb_ne : ∀ k : κ, b k ≠ 0 := fun k h0 ↦ by
    have h1 := b.orthonormal.1 k; rw [h0, norm_zero] at h1; norm_num at h1
  have hmem : ∀ k : κ, -lam k ∈ R.negEigSet K := fun k ↦ by
    obtain ⟨hk, heig⟩ := hb k
    exact ⟨⟨b k, hk⟩, hb_ne k, by simpa only [Complex.ofReal_neg, neg_neg] using heig⟩
  have hinj : Function.Injective (fun k : κ ↦ -lam k) := by
    intro k₁ k₂ hEq
    have hlam : lam k₁ = lam k₂ := neg_inj.mp hEq
    obtain ⟨hk₁, heig₁⟩ := hb k₁
    obtain ⟨hk₂, heig₂⟩ := hb k₂
    obtain ⟨c, hc⟩ := R.eq_smul_of_calLK_eq_smul K heig₁ (hlam ▸ heig₂) (hb_ne k₂)
    dsimp only at hc
    by_contra hne
    have horth : ⟪b k₂, b k₁⟫_ℂ = 0 := b.orthonormal.2 (Ne.symm hne)
    rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k₂] at horth
    have hc0 : c = 0 := by simpa using horth
    rw [hc0, zero_smul] at hc
    exact hb_ne k₁ hc
  intro hfin
  have : Finite (R.negEigSet K) := hfin.to_subtype
  have : Finite κ := Finite.of_injective (fun k : κ ↦ (⟨-lam k, hmem k⟩ : R.negEigSet K))
    (fun _ _ h ↦ hinj (congrArg Subtype.val h))
  let : Fintype κ := Fintype.ofFinite κ
  let toPi : l2Seq →ₗ[ℂ] (κ → ℂ) :=
    { toFun := fun x ↦ (b.repr x : κ → ℂ)
      map_add' := fun _ _ ↦ by ext k; simp
      map_smul' := fun _ _ ↦ by ext k; simp }
  have htoPi_inj : Function.Injective toPi := fun x y hxy ↦
    b.repr.injective (by ext k; exact congrFun hxy k)
  have : FiniteDimensional ℂ l2Seq := Module.Finite.of_injective toPi htoPi_inj
  let T_map : (Fin (Fintype.card κ + 1) → ℂ) →ₗ[ℂ] l2Seq :=
    { toFun := fun c ↦ ∑ i : Fin (Fintype.card κ + 1),
        c i • lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 (pnatOfNatS i.1) 1
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hT_inj : Function.Injective T_map := by
    rw [injective_iff_map_eq_zero]; intro c hc; ext i
    have hi := congrArg (fun u : l2Seq ↦ u (pnatOfNatS i.1)) hc
    simp only [T_map, LinearMap.coe_mk, AddHom.coe_mk, lp.coeFn_zero, Pi.zero_apply] at hi
    rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single i] at hi
    · simpa [lp.single_apply] using hi
    · intro j _ hji
      have hne : pnatOfNatS i.1 ≠ pnatOfNatS j.1 := fun h ↦ hji (Fin.ext (by
        have := congrArg PNat.val h; change i.1 + 1 = j.1 + 1 at this; omega))
      simp [lp.single_apply, hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h1 := LinearMap.finrank_le_finrank_of_injective hT_inj
  have h2 := LinearMap.finrank_le_finrank_of_injective htoPi_inj
  simp only [Module.finrank_pi, Fintype.card_fin] at h1 h2; omega

private lemma negEigSet_inter_Iic_finite (K : ℕ+) (M : ℝ) :
    (R.negEigSet K ∩ Set.Iic M).Finite := by
  by_contra hinf
  have hinf' : (R.negEigSet K ∩ Set.Iic M).Infinite := hinf
  let emb : ℕ ↪ ↥(R.negEigSet K ∩ Set.Iic M) := hinf'.natEmbedding
  let ρ : ℕ → ℝ := fun m ↦ (emb m : ℝ)
  have hρ_inj : Function.Injective ρ := fun _ _ h ↦ emb.injective (Subtype.ext h)
  have hρ_pos : ∀ m : ℕ, 0 < ρ m := fun m ↦ R.pos_of_mem_negEigSet K (emb m).2.1
  choose u hu_norm hu_eig using fun m ↦ R.exists_unit_eigenvector_of_mem_negEigSet K (emb m).2.1
  have hu_ortho : ∀ {m n : ℕ}, m ≠ n → ⟪(u m : l2Seq), (u n : l2Seq)⟫_ℂ = 0 := fun hmn ↦
    R.inner_eq_zero_of_calLK_eigenvectors_ne K (hρ_inj.ne hmn) (hu_eig _) (hu_eig _)
  have hI : Complex.I ∈ (R.calLK K).resolventSet := (R.isSelfAdjoint_calLK K).I_mem_resolventSet
  let R_I : l2Seq →L[ℂ] l2Seq := (R.calLK K).resolvent Complex.I
  have hRI_u : ∀ m : ℕ, R_I (u m : l2Seq) = (Complex.I + (ρ m : ℂ))⁻¹ • (u m : l2Seq) := fun m ↦ by
    have hne : Complex.I + (ρ m : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.im h0; simp at this
    have h1 := LinearPMap.resolvent_smul_sub_apply hI (u m)
    rw [hu_eig m, neg_smul, sub_neg_eq_add, ← add_smul, map_smul] at h1
    change (Complex.I + (ρ m : ℂ)) • R_I (u m : l2Seq) = (u m : l2Seq) at h1
    simpa [smul_smul, inv_mul_cancel₀ hne] using congrArg ((Complex.I + (ρ m : ℂ))⁻¹ • ·) h1
  let δ : ℝ := Real.sqrt (2 / (M ^ 2 + 1))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos two_pos (by positivity))
  have hdist : ∀ {m n : ℕ}, m ≠ n → δ ≤ dist (R_I (u m : l2Seq)) (R_I (u n : l2Seq)) := by
    intro m n hmn; rw [dist_eq_norm, hRI_u m, hRI_u n]
    have hsq : ‖(Complex.I + (ρ m : ℂ))⁻¹ • (u m : l2Seq) -
        (Complex.I + (ρ n : ℂ))⁻¹ • (u n : l2Seq)‖ ^ 2 =
        ‖(Complex.I + (ρ m : ℂ))⁻¹‖ ^ 2 + ‖(Complex.I + (ρ n : ℂ))⁻¹‖ ^ 2 := by
      rw [@norm_sub_sq ℂ, inner_smul_left, inner_smul_right, hu_ortho hmn, mul_zero, mul_zero,
        RCLike.zero_re, norm_smul, norm_smul, hu_norm m, hu_norm n, mul_one, mul_one]; ring
    have hinv_ge : ∀ k : ℕ, (M ^ 2 + 1)⁻¹ ≤ ‖(Complex.I + (ρ k : ℂ))⁻¹‖ ^ 2 := fun k ↦ by
      have hnsq : ‖Complex.I + (ρ k : ℂ)‖ ^ 2 = ρ k ^ 2 + 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      rw [norm_inv, inv_pow, hnsq]
      have hρ_sq : ρ k ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (hρ_pos k).le (emb k).2.2 2
      exact inv_anti₀ (by positivity) (by linarith)
    have hge_sq : δ ^ 2 ≤ ‖(Complex.I + (ρ m : ℂ))⁻¹ • (u m : l2Seq) -
        (Complex.I + (ρ n : ℂ))⁻¹ • (u n : l2Seq)‖ ^ 2 := by
      rw [Real.sq_sqrt (div_nonneg two_pos.le (by positivity)), hsq, div_eq_mul_inv]
      linarith [hinv_ge m, hinv_ge n]
    nlinarith [norm_nonneg ((Complex.I + (ρ m : ℂ))⁻¹ • (u m : l2Seq) -
      (Complex.I + (ρ n : ℂ))⁻¹ • (u n : l2Seq)), hδ_pos]
  have hcomp : IsCompact (_root_.closure (R_I '' Metric.closedBall 0 1)) :=
    ((R.hasCompactResolvent_calLK K).isCompactOperator_resolvent
      hI).isCompact_closure_image_closedBall 1
  obtain ⟨_, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq fun m ↦
    subset_closure ⟨(u m : l2Seq), by simp [hu_norm m], rfl⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_tend.cauchySeq δ hδ_pos
  exact (hdist (hφ_mono (Nat.lt_succ_self N)).ne).not_gt (hN N le_rfl (N + 1) (Nat.le_succ N))

private lemma sInf_isLeast_of_subset_negEigSet (K : ℕ+) {T : Set ℝ} (hTne : T.Nonempty)
    (hTS : T ⊆ R.negEigSet K) : IsLeast T (sInf T) := by
  obtain ⟨t₀, ht₀⟩ := hTne
  have hF_fin : (T ∩ Set.Iic t₀).Finite :=
    (R.negEigSet_inter_Iic_finite K t₀).subset (Set.inter_subset_inter_left _ hTS)
  have hF_ne : hF_fin.toFinset.Nonempty := ⟨t₀, hF_fin.mem_toFinset.mpr ⟨ht₀, le_rfl⟩⟩
  let m : ℝ := hF_fin.toFinset.min' hF_ne
  have hm_mem : m ∈ T ∩ Set.Iic t₀ := hF_fin.mem_toFinset.mp (Finset.min'_mem _ hF_ne)
  have hm_least : IsLeast T m := ⟨hm_mem.1, fun y hy ↦ by
    rcases le_or_gt y t₀ with hle | hgt
    · exact Finset.min'_le _ y (hF_fin.mem_toFinset.mpr ⟨hy, hle⟩)
    · exact hm_mem.2.trans hgt.le⟩
  rwa [hm_least.csInf_eq]

private lemma negEigSet_inter_Ioi_nonempty (K : ℕ+) (M : ℝ) :
    (R.negEigSet K ∩ Set.Ioi M).Nonempty := by
  have hunion : R.negEigSet K = (R.negEigSet K ∩ Set.Iic M) ∪ (R.negEigSet K ∩ Set.Ioi M) := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
    exact ⟨fun hx ↦ (le_or_gt x M).imp (And.intro hx) (And.intro hx),
      fun h ↦ h.elim And.left And.left⟩
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  rw [hemp, Set.union_empty] at hunion
  exact R.negEigSet_infinite K (hunion ▸ R.negEigSet_inter_Iic_finite K M)

/-- The strictly increasing sequence $0 < \rho_0^{(K)} < \rho_1^{(K)} < \cdots$ of negated
eigenvalues of $\mathcal{L}_K$ (equivalently of $L_K$). -/
def rhoSeq (K : ℕ+) : ℕ → ℝ
  | 0 => sInf (R.negEigSet K)
  | j + 1 => sInf (R.negEigSet K ∩ Set.Ioi (rhoSeq K j))

private lemma rhoSeq_zero (K : ℕ+) : R.rhoSeq K 0 = sInf (R.negEigSet K) := rfl
private lemma rhoSeq_succ (K : ℕ+) (j : ℕ) :
    R.rhoSeq K (j + 1) = sInf (R.negEigSet K ∩ Set.Ioi (R.rhoSeq K j)) := rfl

private lemma rhoSeq_spec (K : ℕ+) (j : ℕ) :
    R.rhoSeq K j ∈ R.negEigSet K ∧ R.rhoSeq K j < R.rhoSeq K (j + 1) := by
  have hmem : ∀ n : ℕ, R.rhoSeq K n ∈ R.negEigSet K := fun n ↦ by
    cases n with
    | zero => exact (R.sInf_isLeast_of_subset_negEigSet K (R.negEigSet_infinite K).nonempty
        Set.Subset.rfl).1
    | succ m => exact ((R.sInf_isLeast_of_subset_negEigSet K
        (R.negEigSet_inter_Ioi_nonempty K (R.rhoSeq K m)) Set.inter_subset_left).1).1
  exact ⟨hmem j, ((R.sInf_isLeast_of_subset_negEigSet K
    (R.negEigSet_inter_Ioi_nonempty K (R.rhoSeq K j)) Set.inter_subset_left).1).2⟩

/-- The eigenvalue sequence `R.rhoSeq K` is strictly increasing. -/
theorem rhoSeq_strictMono (K : ℕ+) : StrictMono (R.rhoSeq K) :=
  strictMono_nat_of_lt_succ fun j ↦ (R.rhoSeq_spec K j).2

/-- Every negated eigenvalue `R.rhoSeq K j` is strictly positive. -/
theorem rhoSeq_pos (K : ℕ+) (j : ℕ) : 0 < R.rhoSeq K j :=
  R.pos_of_mem_negEigSet K (R.rhoSeq_spec K j).1

/-- The eigenvalue sequence `R.rhoSeq K` diverges to $+\infty$. -/
theorem tendsto_rhoSeq_atTop (K : ℕ+) : Tendsto (R.rhoSeq K) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  have hfin : {j : ℕ | R.rhoSeq K j ≤ M}.Finite :=
    ((R.negEigSet_inter_Iic_finite K M).preimage (R.rhoSeq_strictMono K).injective.injOn).subset
      fun j hj ↦ ⟨(R.rhoSeq_spec K j).1, hj⟩
  refine ⟨hfin.toFinset.sup id + 1, fun j hj ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hle : j ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hlt.le)
  omega

private lemma range_rhoSeq_eq_negEigSet (K : ℕ+) : Set.range (R.rhoSeq K) = R.negEigSet K := by
  ext y; constructor
  · rintro ⟨j, rfl⟩; exact (R.rhoSeq_spec K j).1
  · intro hy
    have hex : ∃ n : ℕ, y < R.rhoSeq K n := by
      obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (R.tendsto_rhoSeq_atTop K)) (y + 1)
      exact ⟨N, by linarith [hN N le_rfl]⟩
    classical
    let j₀ : ℕ := Nat.find hex
    have hj₀_gt : y < R.rhoSeq K j₀ := Nat.find_spec hex
    have h0_le : R.rhoSeq K 0 ≤ y :=
      (R.sInf_isLeast_of_subset_negEigSet K (R.negEigSet_infinite K).nonempty Set.Subset.rfl).2 hy
    cases hj : j₀ with
    | zero => rw [hj] at hj₀_gt; linarith
    | succ k =>
      rcases eq_or_lt_of_le (not_lt.mp (Nat.find_min hex (by omega)) : R.rhoSeq K k ≤ y) with
        hEq | hk_lt
      · exact ⟨k, hEq⟩
      · have hsucc_le : R.rhoSeq K (k + 1) ≤ y :=
          (R.sInf_isLeast_of_subset_negEigSet K (R.negEigSet_inter_Ioi_nonempty K (R.rhoSeq K k))
            Set.inter_subset_left).2 ⟨hy, hk_lt⟩
        rw [hj] at hj₀_gt; linarith

private lemma exists_phiVec_spec (K : ℕ+) (j : ℕ) :
    ∃ w : l2Seq, ∃ hw : w ∈ (R.calLK K).domain,
      R.calLK K ⟨w, hw⟩ = (-(R.rhoSeq K j) : ℂ) • w ∧
      ‖w‖ = 1 ∧ (∀ n : ℕ+, (w n).im = 0) ∧ 0 < (w 1).re := by
  obtain ⟨u, hu_norm, hu_eig⟩ := R.exists_unit_eigenvector_of_mem_negEigSet K (R.rhoSeq_spec K j).1
  obtain ⟨hw_dom, hw_eig, hw_norm, hw_real, hw1_pos⟩ :=
    R.calLK_conj_eigenvector K (μ := -R.rhoSeq K j) hu_norm
      (by simpa only [Complex.ofReal_neg] using hu_eig)
  exact ⟨_, hw_dom, by simpa only [Complex.ofReal_neg] using hw_eig, hw_norm, hw_real, hw1_pos⟩

/-- The canonical normalized real eigenvector $\phi_j^{(K)} \in \ell^2(\mathbb{Z}_{>0}; \mathbb{C})$
of $\mathcal{L}_K$ associated with $-\rho_j^{(K)}$, normalized so that $\phi_j^{(K)}(1) > 0$. -/
def phiVec (K : ℕ+) (j : ℕ) : l2Seq := (R.exists_phiVec_spec K j).choose

/-- Every canonical eigenvector `R.phiVec K j` belongs to `(R.calLK K).domain`. -/
theorem phiVec_mem_calLK_domain (K : ℕ+) (j : ℕ) : R.phiVec K j ∈ (R.calLK K).domain :=
  (R.exists_phiVec_spec K j).choose_spec.choose

/-- Eigenvalue equation $\mathcal{L}_K \phi_j^{(K)} = -\rho_j^{(K)} \phi_j^{(K)}$. -/
@[simp, grind =]
theorem calLK_phiVec (K : ℕ+) (j : ℕ) :
    R.calLK K ⟨R.phiVec K j, R.phiVec_mem_calLK_domain K j⟩ =
      (-(R.rhoSeq K j) : ℂ) • R.phiVec K j :=
  (R.exists_phiVec_spec K j).choose_spec.choose_spec.1

/-- Every canonical eigenvector `R.phiVec K j` has unit norm in `l2Seq`. -/
@[simp, grind =]
theorem norm_phiVec (K : ℕ+) (j : ℕ) : ‖R.phiVec K j‖ = 1 :=
  (R.exists_phiVec_spec K j).choose_spec.choose_spec.2.1

/-- Every canonical eigenvector `R.phiVec K j` is real-valued at every coordinate. -/
theorem phiVec_im_eq_zero (K : ℕ+) (j : ℕ) (n : ℕ+) : (R.phiVec K j n).im = 0 :=
  (R.exists_phiVec_spec K j).choose_spec.choose_spec.2.2.1 n

/-- The first coordinate of `R.phiVec K j` has strictly positive real part. -/
theorem phiVec_one_re_pos (K : ℕ+) (j : ℕ) : 0 < (R.phiVec K j 1).re :=
  (R.exists_phiVec_spec K j).choose_spec.choose_spec.2.2.2

/-- The canonical eigenvectors `R.phiVec K` form an orthonormal family in `l2Seq`. -/
theorem orthonormal_phiVec (K : ℕ+) : Orthonormal ℂ (R.phiVec K) :=
  ⟨R.norm_phiVec K, fun _ _ hij ↦ R.inner_eq_zero_of_calLK_eigenvectors_ne K
    ((R.rhoSeq_strictMono K).injective.ne hij) (R.calLK_phiVec K _) (R.calLK_phiVec K _)⟩

private lemma orthogonal_span_range_phiVec_eq_bot (K : ℕ+) :
    (Submodule.span ℂ (Set.range (R.phiVec K)))ᗮ = ⊥ := by
  obtain ⟨κ, b, lam, hb⟩ :=
    (R.isSelfAdjoint_calLK K).exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent
      (R.hasCompactResolvent_calLK K)
  rw [Submodule.eq_bot_iff]
  intro y hy
  apply b.repr.injective
  ext k
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
  obtain ⟨hk, heig⟩ := hb k
  have hbk0 : b k ≠ 0 := fun h0 ↦ by
    have h1 := b.orthonormal.1 k; rw [h0, norm_zero] at h1; norm_num at h1
  have hmem : -lam k ∈ R.negEigSet K :=
    ⟨⟨b k, hk⟩, hbk0, by simpa only [Complex.ofReal_neg, neg_neg] using heig⟩
  obtain ⟨j, hj⟩ := (R.range_rhoSeq_eq_negEigSet K).symm ▸ hmem
  have hphi0 : R.phiVec K j ≠ 0 := fun h0 ↦ by
    have h1 := R.norm_phiVec K j; rw [h0, norm_zero] at h1; norm_num at h1
  have heig' : R.calLK K ⟨b k, hk⟩ = (-(R.rhoSeq K j) : ℂ) • b k := by
    rw [heig, hj, Complex.ofReal_neg, neg_neg]
  obtain ⟨c, hc⟩ := R.eq_smul_of_calLK_eq_smul K heig' (R.calLK_phiVec K j) hphi0
  dsimp only at hc
  rw [hc, inner_smul_left,
    (Submodule.mem_orthogonal _ y).mp hy _ (Submodule.subset_span ⟨j, rfl⟩), mul_zero]

/-- The canonical real orthonormal Hilbert basis $(\phi_j^{(K)})_{j \ge 0}$ of `l2Seq` consisting
of eigenvectors of $\mathcal{L}_K$. -/
def phiBasis (K : ℕ+) : HilbertBasis ℕ ℂ l2Seq :=
  HilbertBasis.mkOfOrthogonalEqBot (R.orthonormal_phiVec K)
    (R.orthogonal_span_range_phiVec_eq_bot K)

@[simp, grind =]
lemma phiBasis_apply (K : ℕ+) (j : ℕ) : R.phiBasis K j = R.phiVec K j := by
  change (HilbertBasis.mkOfOrthogonalEqBot (R.orthonormal_phiVec K)
    (R.orthogonal_span_range_phiVec_eq_bot K)) j = R.phiVec K j
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Unitary diagonalization of `R.calLK K` in the eigenbasis `R.phiBasis K`. -/
theorem calLK_eq_unitaryConj_lpDiagonalOp (K : ℕ+) :
    R.calLK K =
      LinearPMap.unitaryConj (R.phiBasis K).repr.symm
        (MeasureTheory.lpDiagonalOp (fun j : ℕ ↦ (-(R.rhoSeq K j) : ℂ))) := by
  let Λ : ℕ → ℂ := fun j ↦ (-(R.rhoSeq K j) : ℂ)
  let D : l2Seq →ₗ.[ℂ] l2Seq :=
    LinearPMap.unitaryConj (R.phiBasis K).repr.symm (MeasureTheory.lpDiagonalOp Λ)
  have hDsa : IsSelfAdjoint D := by
    have hfun : (fun j : ℕ ↦ ((-R.rhoSeq K j : ℝ) : ℂ)) = Λ := funext fun j ↦ Complex.ofReal_neg _
    simpa only [D, hfun] using
      MeasureTheory.isSelfAdjoint_unitaryConj_lpDiagonalOp_ofReal
        (fun j : ℕ ↦ -R.rhoSeq K j) (R.phiBasis K).repr.symm
  have hcoord : ∀ (x : (R.calLK K).domain) (j : ℕ),
      ((R.phiBasis K).repr (R.calLK K x)) j = Λ j * ((R.phiBasis K).repr (x : l2Seq)) j := by
    intro x j
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, R.phiBasis_apply,
      ← (R.isSelfAdjoint_calLK K).isFormalAdjoint ⟨R.phiVec K j, R.phiVec_mem_calLK_domain K j⟩ x,
      R.calLK_phiVec K j, inner_smul_left]
    simp only [Λ, map_neg, Complex.conj_ofReal]
  have hdom : (R.calLK K).domain ≤ D.domain := fun x hx ↦ by
    rw [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
      MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff]
    have heq : (fun j : ℕ ↦ Λ j * ((R.phiBasis K).repr x) j) =
        ((R.phiBasis K).repr (R.calLK K ⟨x, hx⟩) : ℕ → ℂ) :=
      funext fun j ↦ (hcoord ⟨x, hx⟩ j).symm
    exact heq ▸ lp.memℓp _
  refine (R.isSelfAdjoint_calLK K).eq_of_le hDsa ⟨hdom, fun x y hxy ↦ ?_⟩
  rw [← (Subtype.ext hxy : (⟨(x : l2Seq), hdom x.2⟩ : D.domain) = y), LinearPMap.unitaryConj_apply]
  apply (R.phiBasis K).repr.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext j
  rw [MeasureTheory.lpDiagonalOp_apply]
  exact hcoord x j

/-- Exact spectrum of `R.calLK K`: $\sigma(\mathcal{L}_K) = \{-\rho_j^{(K)} : j \in \mathbb{N}\}$.
-/
theorem calLK_spectrum_eq (K : ℕ+) :
    (R.calLK K).spectrum = Set.range (fun j : ℕ ↦ (-(R.rhoSeq K j) : ℂ)) := by
  let Λ : ℕ → ℂ := fun j ↦ (-(R.rhoSeq K j) : ℂ)
  rw [R.calLK_eq_unitaryConj_lpDiagonalOp K, LinearPMap.spectrum_unitaryConj]
  ext z
  simp only [LinearPMap.mem_spectrum_iff, Set.mem_range]
  constructor
  · intro hz
    by_contra hnot
    have hne : ∀ j : ℕ, z ≠ Λ j := fun j hEq ↦ hnot ⟨j, hEq.symm⟩
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (R.tendsto_rhoSeq_atTop K)) (|z.re| + 1)
    let C : ℝ := max 1 (∑ k ∈ Finset.range N, ‖(z - Λ k)⁻¹‖)
    have hC : ∀ j : ℕ, ‖(z - Λ j)⁻¹‖ ≤ C := fun j ↦ by
      by_cases hj : j < N
      · exact (Finset.single_le_sum (f := fun k ↦ ‖(z - Λ k)⁻¹‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr hj)).trans (le_max_right _ _)
      · have hre_ge : |z.re| + 1 ≤ R.rhoSeq K j := hN j (Nat.le_of_not_lt hj)
        have hre_eq : (z - Λ j).re = z.re + R.rhoSeq K j := by
          dsimp only [Λ]; simp [sub_eq_add_neg]
        have h1 : (1 : ℝ) ≤ ‖z - Λ j‖ :=
          (by linarith [neg_abs_le z.re] : (1 : ℝ) ≤ (z - Λ j).re).trans
            ((le_abs_self _).trans (Complex.abs_re_le_norm _))
        rw [norm_inv]
        exact (inv_le_one_of_one_le₀ h1).trans (le_max_left _ _)
    let d : lp (fun _ : ℕ ↦ ℂ) ⊤ :=
      ⟨fun j ↦ (z - Λ j)⁻¹, memℓp_infty ⟨C, by rintro _ ⟨j, rfl⟩; exact hC j⟩⟩
    have hres : LinearPMap.IsResolventAt (MeasureTheory.lpDiagonalOp Λ) z (lp.diagonalCLM d) := by
      have hmem : ∀ y : lp (fun _ : ℕ ↦ ℂ) 2,
          lp.diagonalCLM d y ∈ (MeasureTheory.lpDiagonalOp Λ).domain := fun y ↦ by
        rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff]
        have hfun : (fun j ↦ Λ j * lp.diagonalCLM d y j) =
            (fun j ↦ z * lp.diagonalCLM d y j - y j) := by
          ext j; rw [lp.diagonalCLM_apply]
          change Λ j * ((z - Λ j)⁻¹ * y j) = z * ((z - Λ j)⁻¹ * y j) - y j
          field_simp [sub_ne_zero.mpr (hne j)]; ring
        exact hfun ▸ ((lp.memℓp (lp.diagonalCLM d y)).const_smul z).sub (lp.memℓp y)
      refine ⟨hmem, fun y ↦ ?_, fun x ↦ ?_⟩
      · ext j
        simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          MeasureTheory.lpDiagonalOp_apply, lp.diagonalCLM_apply]
        change z * ((z - Λ j)⁻¹ * y j) - Λ j * ((z - Λ j)⁻¹ * y j) = y j
        field_simp [sub_ne_zero.mpr (hne j)]
      · ext j
        simp only [lp.diagonalCLM_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, MeasureTheory.lpDiagonalOp_apply]
        change (z - Λ j)⁻¹ * (z * (x : lp (fun _ : ℕ ↦ ℂ) 2) j -
          Λ j * (x : lp (fun _ : ℕ ↦ ℂ) 2) j) = (x : lp (fun _ : ℕ ↦ ℂ) 2) j
        field_simp [sub_ne_zero.mpr (hne j)]
    exact hz hres.mem_resolventSet
  · rintro ⟨j, rfl⟩ hres
    have h0 := congrArg (fun v : (MeasureTheory.lpDiagonalOp Λ).domain ↦
      ((v : lp (fun _ : ℕ ↦ ℂ) 2) j))
      (LinearPMap.eq_zero_of_apply_eq_smul hres _ (MeasureTheory.lpDiagonalOp_single Λ j (1 : ℂ)))
    simp [lp.single_apply] at h0

/-- Any eigenvector of `R.calLK K` for `-(R.rhoSeq K j)` is a complex scalar multiple of
`R.phiVec K j`. -/
theorem eq_smul_phiVec_of_calLK_eq (K : ℕ+) (j : ℕ) {v : (R.calLK K).domain}
    (hv : R.calLK K v = (-(R.rhoSeq K j) : ℂ) • (v : l2Seq)) :
    ∃ c : ℂ, (v : l2Seq) = c • R.phiVec K j := by
  have hphi0 : R.phiVec K j ≠ 0 := fun h0 ↦ by
    have h1 := R.norm_phiVec K j; rw [h0, norm_zero] at h1; norm_num at h1
  exact R.eq_smul_of_calLK_eq_smul K hv (R.calLK_phiVec K j) hphi0

/-- Every nonzero eigenvector of `R.calLK K` has eigenvalue `-(R.rhoSeq K j)` for a unique
index `j : ℕ`. -/
theorem exists_rhoSeq_of_eigenvector (K : ℕ+) {μ : ℂ} {v : (R.calLK K).domain}
    (hv0 : (v : l2Seq) ≠ 0) (hv : R.calLK K v = μ • (v : l2Seq)) :
    ∃! j : ℕ, μ = (-(R.rhoSeq K j) : ℂ) := by
  have him : μ.im = 0 := by
    by_contra hne
    exact hv0 ((R.isSelfAdjoint_calLK K).isFormalAdjoint.eq_zero_of_apply_eq_smul hne hv)
  have hμ_eq : μ = (-((-μ.re) : ℝ) : ℂ) := by apply Complex.ext <;> simp [him]
  have hmem : -μ.re ∈ R.negEigSet K := ⟨v, hv0, hμ_eq ▸ hv⟩
  obtain ⟨j, hj⟩ := (R.range_rhoSeq_eq_negEigSet K).symm ▸ hmem
  refine ⟨j, ?_, fun k hk ↦ ?_⟩
  · dsimp only; rw [hj]; exact hμ_eq
  · have hEq : (-(R.rhoSeq K k) : ℂ) = (-(R.rhoSeq K j) : ℂ) := hk.symm.trans (hj ▸ hμ_eq)
    have hre := congrArg Complex.re hEq
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    exact (R.rhoSeq_strictMono K).injective (by linarith)

end EigenbasisAndSpectrum

/-! ### 4. Weighted Space `Lp ℂ 2 (R.piMeasure K)`, `piSqrtEquiv`, `opLK`, and `psiBasis` -/

section WeightedSpace

/-- Because `R.piMeasure K` assigns strictly positive weight to every $n \in \mathbb{Z}_{>0}$,
almost-everywhere equality with respect to `R.piMeasure K` is pointwise equality everywhere. -/
theorem ae_piMeasure_iff_forall (K : ℕ+) {α : Type*} {f g : ℕ+ → α} :
    f =ᵐ[R.piMeasure K] g ↔ ∀ n : ℕ+, f n = g n := by
  refine ⟨fun hae n ↦ ?_, fun h ↦ Eventually.of_forall h⟩
  by_contra hne
  have hzero : R.piMeasure K {m : ℕ+ | ¬ f m = g m} = 0 := ae_iff.mp hae
  have hle : R.piMeasure K {n} ≤ R.piMeasure K {m : ℕ+ | ¬ f m = g m} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [hzero, nonpos_iff_eq_zero] at hle
  have hsing : R.piMeasure K {n} = ENNReal.ofReal (R.piWeight K n) := by
    rw [R.piMeasure_def, withDensity_apply _ (measurableSet_singleton n),
      lintegral_singleton, Measure.count_singleton, mul_one]
  rw [hsing, ENNReal.ofReal_eq_zero] at hle
  exact (R.piWeight_pos K n).not_ge hle

private lemma eLpNorm_piMeasure_eq (K : ℕ+) (g : ℕ+ → ℂ) :
    eLpNorm g 2 (R.piMeasure K) =
      (∑' n : ℕ+, ENNReal.ofReal (R.piWeight K n * ‖g n‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (measurable_of_countable g).aestronglyMeasurable, ENNReal.toReal_ofNat,
    R.piMeasure_def, lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
      (measurable_of_countable _), lintegral_count]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [Pi.mul_apply, ENNReal.ofReal_mul (R.piWeight_pos K n).le]
  congr 1
  rw [← ofReal_norm (g n),
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]

private lemma eLpNorm_piSqrt_eq (K : ℕ+) (φ : l2Seq) :
    eLpNorm (fun n : ℕ+ ↦ ((Real.sqrt (R.piWeight K n))⁻¹ : ℂ) * φ n) 2 (R.piMeasure K) =
      ENNReal.ofReal ‖φ‖ := by
  rw [R.eLpNorm_piMeasure_eq K]
  have hterm : ∀ n : ℕ+,
      ENNReal.ofReal (R.piWeight K n * ‖((Real.sqrt (R.piWeight K n))⁻¹ : ℂ) * φ n‖ ^ 2) =
      ENNReal.ofReal (‖φ n‖ ^ 2) := fun n ↦ by
    congr 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      inv_pow, Real.sq_sqrt (R.piWeight_pos K n).le, ← mul_assoc,
      mul_inv_cancel₀ (R.piWeight_pos K n).ne', one_mul]
  simp_rw [hterm]
  have hsum : Summable (fun n : ℕ+ ↦ ‖φ n‖ ^ 2) :=
    memℓp_two_iff_summable_norm_sqS.mp (lp.memℓp φ)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum, ← l2Seq_norm_sq_eq_tsum,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg φ)]

private lemma memLp_piSqrt (K : ℕ+) (φ : l2Seq) :
    MemLp (fun n : ℕ+ ↦ ((Real.sqrt (R.piWeight K n))⁻¹ : ℂ) * φ n) 2 (R.piMeasure K) := by
  rw [memLp_iff, R.eLpNorm_piSqrt_eq K φ]
  exact ENNReal.ofReal_lt_top

private lemma memℓp_mul_sqrt_piWeight (K : ℕ+) (f : Lp ℂ 2 (R.piMeasure K)) :
    Memℓp (fun n : ℕ+ ↦ (Real.sqrt (R.piWeight K n) : ℂ) * (f : ℕ+ → ℂ) n) 2 := by
  rw [memℓp_two_iff_summable_norm_sqS]
  have hfin : eLpNorm (f : ℕ+ → ℂ) 2 (R.piMeasure K) < ⊤ := Lp.memLp f
  rw [R.eLpNorm_piMeasure_eq K] at hfin
  have hne : (∑' n : ℕ+, ENNReal.ofReal (R.piWeight K n * ‖(f : ℕ+ → ℂ) n‖ ^ 2)) ≠ ⊤ := fun htop ↦
    lt_irrefl ⊤ (by simpa only [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      hfin)
  have hnn : Summable (fun n : ℕ+ ↦ (R.piWeight K n * ‖(f : ℕ+ → ℂ) n‖ ^ 2).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp hne
  refine (NNReal.summable_coe.mpr hnn).congr fun n ↦ ?_
  rw [Real.coe_toNNReal _ (mul_nonneg (R.piWeight_pos K n).le (sq_nonneg _)), norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (R.piWeight_pos K n).le]

/-- Unitary equivalence $(\Pi^{(K)})^{-1/2} : \ell^2(\mathbb{Z}_{>0}; \mathbb{C}) \xrightarrow{\sim}
L^2(\pi^{(K)}; \mathbb{C})$ sending $\varphi$ to $n \mapsto (\pi_n^{(K)})^{-1/2} \varphi(n)$. -/
def piSqrtEquiv (K : ℕ+) : l2Seq ≃ₗᵢ[ℂ] Lp ℂ 2 (R.piMeasure K) where
  toFun φ := (R.memLp_piSqrt K φ).toLp _
  map_add' φ₁ φ₂ := by
    apply Lp.ext
    filter_upwards [(R.memLp_piSqrt K (φ₁ + φ₂)).coeFn_toLp,
      Lp.coeFn_add ((R.memLp_piSqrt K φ₁).toLp _) ((R.memLp_piSqrt K φ₂).toLp _),
      (R.memLp_piSqrt K φ₁).coeFn_toLp, (R.memLp_piSqrt K φ₂).coeFn_toLp] with n h12 hadd h1 h2
    simp only [Pi.add_apply, lp.coeFn_add] at h12 hadd ⊢
    rw [h12, hadd, h1, h2, mul_add]
  map_smul' c φ := by
    apply Lp.ext
    filter_upwards [(R.memLp_piSqrt K (c • φ)).coeFn_toLp,
      Lp.coeFn_smul c ((R.memLp_piSqrt K φ).toLp _),
      (R.memLp_piSqrt K φ).coeFn_toLp] with n hcf hsmul hf
    simp only [RingHom.id_apply, Pi.smul_apply, lp.coeFn_smul, smul_eq_mul] at hcf hsmul ⊢
    rw [hcf, hsmul, hf]; ring
  invFun f := ⟨fun n ↦ (Real.sqrt (R.piWeight K n) : ℂ) * (f : ℕ+ → ℂ) n,
    R.memℓp_mul_sqrt_piWeight K f⟩
  left_inv φ := by
    have hae := (R.ae_piMeasure_iff_forall K).mp (R.memLp_piSqrt K φ).coeFn_toLp
    ext n
    change (Real.sqrt (R.piWeight K n) : ℂ) * ((R.memLp_piSqrt K φ).toLp _ : ℕ+ → ℂ) n = φ n
    rw [hae n, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (R.piWeight_pos K n)).ne'),
      one_mul]
  right_inv f := by
    apply Lp.ext
    refine ((R.memLp_piSqrt K _).coeFn_toLp).trans (Eventually.of_forall fun n ↦ ?_)
    change ((Real.sqrt (R.piWeight K n))⁻¹ : ℂ) *
      ((Real.sqrt (R.piWeight K n) : ℂ) * (f : ℕ+ → ℂ) n) = (f : ℕ+ → ℂ) n
    rw [← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (R.piWeight_pos K n)).ne'),
      one_mul]
  norm_map' φ := by
    change ‖(R.memLp_piSqrt K φ).toLp _‖ = ‖φ‖
    rw [Lp.norm_toLp, R.eLpNorm_piSqrt_eq K φ, ENNReal.toReal_ofReal (norm_nonneg φ)]

/-- Almost-everywhere (hence everywhere) pointwise formula for `R.piSqrtEquiv K`. -/
theorem piSqrtEquiv_apply_eq (K : ℕ+) (φ : l2Seq) :
    (R.piSqrtEquiv K φ : ℕ+ → ℂ) =ᵐ[R.piMeasure K]
      fun n ↦ ((Real.sqrt (R.piWeight K n))⁻¹ : ℂ) * φ n :=
  (R.memLp_piSqrt K φ).coeFn_toLp

/-- Pointwise formula for `(R.piSqrtEquiv K).symm`. -/
theorem piSqrtEquiv_symm_apply (K : ℕ+) (f : Lp ℂ 2 (R.piMeasure K)) (n : ℕ+) :
    ((R.piSqrtEquiv K).symm f) n = (Real.sqrt (R.piWeight K n) : ℂ) * (f : ℕ+ → ℂ) n := by rfl

/-- Canonical pointwise evaluation on `Lp ℂ 2 (R.piMeasure K)` induced by `R.piSqrtEquiv K`. -/
def toFunPi (K : ℕ+) (f : Lp ℂ 2 (R.piMeasure K)) (n : ℕ+) : ℂ :=
  ((Real.sqrt (R.piWeight K n))⁻¹ : ℂ) * ((R.piSqrtEquiv K).symm f) n

lemma toFunPi_def (K : ℕ+) (f : Lp ℂ 2 (R.piMeasure K)) (n : ℕ+) :
    R.toFunPi K f n = ((Real.sqrt (R.piWeight K n))⁻¹ : ℂ) * ((R.piSqrtEquiv K).symm f) n := by
  rfl

/-- `R.toFunPi K f` agrees everywhere with the `Lp` function coercion `(f : ℕ+ → ℂ)`. -/
theorem toFunPi_eq_coeFn (K : ℕ+) (f : Lp ℂ 2 (R.piMeasure K)) (n : ℕ+) :
    R.toFunPi K f n = (f : ℕ+ → ℂ) n := by
  rw [R.toFunPi_def, R.piSqrtEquiv_symm_apply, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (R.piWeight_pos K n)).ne'),
    one_mul]

/-- The `Lp` representative of `f` is almost-everywhere equal to `R.toFunPi K f`. -/
theorem coeFn_ae_eq_toFunPi (K : ℕ+) (f : Lp ℂ 2 (R.piMeasure K)) :
    (f : ℕ+ → ℂ) =ᵐ[R.piMeasure K] R.toFunPi K f :=
  Eventually.of_forall fun n ↦ (R.toFunPi_eq_coeFn K f n).symm

/-- Exact pointwise evaluation of `R.piSqrtEquiv K φ`. -/
@[simp, grind =]
theorem toFunPi_piSqrtEquiv (K : ℕ+) (φ : l2Seq) (n : ℕ+) :
    R.toFunPi K (R.piSqrtEquiv K φ) n = ((Real.sqrt (R.piWeight K n))⁻¹ : ℂ) * φ n := by
  rw [R.toFunPi_def, LinearIsometryEquiv.symm_apply_apply]

lemma piSqrtEquiv_symm_apply_eq_toFunPi (K : ℕ+) (f : Lp ℂ 2 (R.piMeasure K)) (n : ℕ+) :
    ((R.piSqrtEquiv K).symm f) n = (Real.sqrt (R.piWeight K n) : ℂ) * R.toFunPi K f n := by
  rw [R.piSqrtEquiv_symm_apply, R.toFunPi_eq_coeFn]

@[simp, grind =]
lemma toFunPi_add (K : ℕ+) (f g : Lp ℂ 2 (R.piMeasure K)) (n : ℕ+) :
    R.toFunPi K (f + g) n = R.toFunPi K f n + R.toFunPi K g n := by
  simp only [R.toFunPi_def, map_add, lp.coeFn_add, Pi.add_apply, mul_add]

@[simp, grind =]
lemma toFunPi_smul (K : ℕ+) (c : ℂ) (f : Lp ℂ 2 (R.piMeasure K)) (n : ℕ+) :
    R.toFunPi K (c • f) n = c * R.toFunPi K f n := by
  simp only [R.toFunPi_def, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem toFunPi_ext (K : ℕ+) {f g : Lp ℂ 2 (R.piMeasure K)}
    (h : ∀ n : ℕ+, R.toFunPi K f n = R.toFunPi K g n) : f = g := by
  apply (R.piSqrtEquiv K).symm.injective
  ext n
  rw [R.piSqrtEquiv_symm_apply_eq_toFunPi, R.piSqrtEquiv_symm_apply_eq_toFunPi, h n]

/-- Weighted inner product formula in `Lp ℂ 2 (R.piMeasure K)` in terms of `R.toFunPi K`. -/
theorem inner_piMeasure_eq_tsum (K : ℕ+) (f g : Lp ℂ 2 (R.piMeasure K)) :
    ⟪f, g⟫_ℂ = ∑' n : ℕ+, (R.piWeight K n : ℂ) *
      starRingEnd ℂ (R.toFunPi K f n) * R.toFunPi K g n := by
  rw [← (R.piSqrtEquiv K).symm.inner_map_map f g, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [R.piSqrtEquiv_symm_apply_eq_toFunPi, R.piSqrtEquiv_symm_apply_eq_toFunPi,
    RCLike.inner_apply, mul_comm, map_mul, Complex.conj_ofReal]
  have hsq : (Real.sqrt (R.piWeight K n) : ℂ) * (Real.sqrt (R.piWeight K n) : ℂ) =
      (R.piWeight K n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (R.piWeight_pos K n).le]
  linear_combination starRingEnd ℂ (R.toFunPi K f n) * R.toFunPi K g n * hsq

/-- The killed birth-and-death generator $L_K$ on `Lp ℂ 2 (R.piMeasure K)`, defined as the
unitary conjugate $(\Pi^{(K)})^{-1/2} \mathcal{L}_K (\Pi^{(K)})^{1/2}$ of `R.calLK K`. -/
def opLK (K : ℕ+) : Lp ℂ 2 (R.piMeasure K) →ₗ.[ℂ] Lp ℂ 2 (R.piMeasure K) :=
  LinearPMap.unitaryConj (R.piSqrtEquiv K) (R.calLK K)

lemma opLK_def (K : ℕ+) :
    R.opLK K = LinearPMap.unitaryConj (R.piSqrtEquiv K) (R.calLK K) := by rfl

/-- The weighted generator `R.opLK K` is self-adjoint on `Lp ℂ 2 (R.piMeasure K)`. -/
theorem isSelfAdjoint_opLK (K : ℕ+) : IsSelfAdjoint (R.opLK K) :=
  LinearPMap.isSelfAdjoint_unitaryConj (R.isSelfAdjoint_calLK K)

/-- The weighted generator `R.opLK K` has compact resolvent on `Lp ℂ 2 (R.piMeasure K)`. -/
theorem hasCompactResolvent_opLK (K : ℕ+) : (R.opLK K).HasCompactResolvent := by
  rw [(R.isSelfAdjoint_opLK K).hasCompactResolvent_iff_isCompactOperator_resolvent
    (z := Complex.I) (by simp)]
  have hI : Complex.I ∈ (R.calLK K).resolventSet := (R.isSelfAdjoint_calLK K).I_mem_resolventSet
  rw [R.opLK_def K, LinearPMap.resolvent_unitaryConj (R.piSqrtEquiv K) hI]
  have hcomp := (R.hasCompactResolvent_calLK K).isCompactOperator_resolvent hI
  rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact (hcomp.comp_clm _).clm_comp _

/-- The weighted operator `R.opLK K` has the same spectrum as `R.calLK K`. -/
theorem opLK_spectrum_eq (K : ℕ+) : (R.opLK K).spectrum = (R.calLK K).spectrum := by
  rw [R.opLK_def K, LinearPMap.spectrum_unitaryConj]

/-- Exact spectrum of `R.opLK K`: $\sigma(L_K) = \{-\rho_j^{(K)} : j \in \mathbb{N}\}$. -/
theorem opLK_spectrum_eq_range (K : ℕ+) :
    (R.opLK K).spectrum = Set.range (fun j : ℕ ↦ (-(R.rhoSeq K j) : ℂ)) := by
  rw [R.opLK_spectrum_eq K, R.calLK_spectrum_eq K]

/-- Pointwise action of `R.opLK K` via the formal birth-and-death generator `R.formalLKB K`. -/
theorem toFunPi_opLK (K : ℕ+) (f : (R.opLK K).domain) (n : ℕ+) :
    R.toFunPi K (R.opLK K f) n =
      R.formalLKB K (R.toFunPi K (f : Lp ℂ 2 (R.piMeasure K))) n := by
  let u : (R.calLK K).domain :=
    ⟨(R.piSqrtEquiv K).symm (f : Lp ℂ 2 (R.piMeasure K)),
      LinearPMap.mem_unitaryConj_domain_iff.mp f.2⟩
  have hop : R.opLK K f = R.piSqrtEquiv K (R.calLK K u) :=
    LinearPMap.unitaryConj_apply (R.piSqrtEquiv K) (R.calLK K) f
  rw [hop, R.toFunPi_piSqrtEquiv, R.calLK_apply]
  have hu_eq : (fun m : ℕ+ ↦ (u : l2Seq) m) =
      fun m : ℕ+ ↦ (Real.sqrt (R.piWeight K m) : ℂ) *
        R.toFunPi K (f : Lp ℂ 2 (R.piMeasure K)) m :=
    funext fun m ↦ R.piSqrtEquiv_symm_apply_eq_toFunPi K (f : Lp ℂ 2 (R.piMeasure K)) m
  rw [hu_eq, R.formalLK_sqrt_piWeight_mul, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (R.piWeight_pos K n)).ne'),
    one_mul]

/-- The canonical normalized real eigenvector $\psi_j^{(K)} = (\Pi^{(K)})^{-1/2} \phi_j^{(K)}$
of $L_K$ in `Lp ℂ 2 (R.piMeasure K)`. -/
def psiVec (K : ℕ+) (j : ℕ) : Lp ℂ 2 (R.piMeasure K) := R.piSqrtEquiv K (R.phiVec K j)

lemma psiVec_def (K : ℕ+) (j : ℕ) : R.psiVec K j = R.piSqrtEquiv K (R.phiVec K j) := by rfl

/-- The canonical orthonormal eigenbasis $(\psi_j^{(K)})_{j \ge 0}$ of `Lp ℂ 2 (R.piMeasure K)`.
-/
def psiBasis (K : ℕ+) : HilbertBasis ℕ ℂ (Lp ℂ 2 (R.piMeasure K)) :=
  (R.phiBasis K).mapₗᵢ (R.piSqrtEquiv K)

@[simp, grind =]
lemma psiBasis_apply (K : ℕ+) (j : ℕ) : R.psiBasis K j = R.psiVec K j := by
  change ((R.phiBasis K).mapₗᵢ (R.piSqrtEquiv K)) j = R.psiVec K j
  rw [HilbertBasis.mapₗᵢ_apply, R.phiBasis_apply, R.psiVec_def]

/-- Every canonical weighted eigenvector `R.psiVec K j` belongs to `(R.opLK K).domain`. -/
theorem psiVec_mem_opLK_domain (K : ℕ+) (j : ℕ) : R.psiVec K j ∈ (R.opLK K).domain :=
  LinearPMap.map_mem_unitaryConj_domain (R.piSqrtEquiv K) (R.calLK K)
    ⟨R.phiVec K j, R.phiVec_mem_calLK_domain K j⟩

/-- Eigenvalue equation $L_K \psi_j^{(K)} = -\rho_j^{(K)} \psi_j^{(K)}$ in
`Lp ℂ 2 (R.piMeasure K)`. -/
@[simp, grind =]
theorem opLK_psiVec (K : ℕ+) (j : ℕ) :
    R.opLK K ⟨R.psiVec K j, R.psiVec_mem_opLK_domain K j⟩ =
      (-(R.rhoSeq K j) : ℂ) • R.psiVec K j := by
  have h := LinearPMap.unitaryConj_apply_map (R.piSqrtEquiv K) (R.calLK K)
    ⟨R.phiVec K j, R.phiVec_mem_calLK_domain K j⟩
  rw [R.calLK_phiVec K j, map_smul] at h
  exact h

/-- Pointwise formula $\psi_j^{(K)}(n) = (\pi_n^{(K)})^{-1/2} \phi_j^{(K)}(n)$. -/
theorem toFunPi_psiVec (K : ℕ+) (j : ℕ) (n : ℕ+) :
    R.toFunPi K (R.psiVec K j) n = ((Real.sqrt (R.piWeight K n))⁻¹ : ℂ) * R.phiVec K j n := by
  rw [R.psiVec_def, R.toFunPi_piSqrtEquiv]

@[simp, grind =]
theorem norm_psiVec (K : ℕ+) (j : ℕ) : ‖R.psiVec K j‖ = 1 := by
  rw [R.psiVec_def, (R.piSqrtEquiv K).norm_map, R.norm_phiVec]

theorem orthonormal_psiVec (K : ℕ+) : Orthonormal ℂ (R.psiVec K) := by
  have hfun : ⇑(R.psiBasis K) = R.psiVec K := funext (R.psiBasis_apply K)
  exact hfun ▸ (R.psiBasis K).orthonormal

theorem toFunPi_psiVec_im_eq_zero (K : ℕ+) (j : ℕ) (n : ℕ+) :
    (R.toFunPi K (R.psiVec K j) n).im = 0 := by
  rw [R.toFunPi_psiVec, ← Complex.ofReal_inv, Complex.im_ofReal_mul, R.phiVec_im_eq_zero, mul_zero]

theorem toFunPi_psiVec_one_re_pos (K : ℕ+) (j : ℕ) :
    0 < (R.toFunPi K (R.psiVec K j) 1).re := by
  rw [R.toFunPi_psiVec, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (R.piWeight_pos K 1))) (R.phiVec_one_re_pos K j)

private def sqrtPiSeq (K : ℕ+) : l2Seq :=
  ⟨fun n ↦ (Real.sqrt (R.piWeight K n) : ℂ), by
    change Memℓp (fun n : ℕ+ ↦ (Real.sqrt (R.piWeight K n) : ℂ)) 2
    rw [memℓp_two_iff_summable_norm_sqS]
    refine (R.summable_piWeight K).congr fun n ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (R.piWeight_pos K n).le]⟩

/-- The constant-one function $\mathbf{1} = (1, 1, \dots)$ in `Lp ℂ 2 (R.piMeasure K)`. -/
def constOnePi (K : ℕ+) : Lp ℂ 2 (R.piMeasure K) := R.piSqrtEquiv K (R.sqrtPiSeq K)

/-- `R.constOnePi K` evaluates identically to `1` at every $n \in \mathbb{Z}_{>0}$. -/
@[simp, grind =]
theorem toFunPi_constOnePi (K : ℕ+) (n : ℕ+) : R.toFunPi K (R.constOnePi K) n = 1 := by
  rw [constOnePi, R.toFunPi_piSqrtEquiv]
  change ((Real.sqrt (R.piWeight K n))⁻¹ : ℂ) * (Real.sqrt (R.piWeight K n) : ℂ) = 1
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (R.piWeight_pos K n)).ne')

/-- Squared norm of the constant-one vector: $\|\mathbf{1}\|_{\pi^{(K)}}^2 =
\sum_{n \ge 1} \pi_n^{(K)}$. -/
theorem norm_sq_constOnePi (K : ℕ+) : ‖R.constOnePi K‖ ^ 2 = ∑' n : ℕ+, R.piWeight K n := by
  rw [constOnePi, (R.piSqrtEquiv K).norm_map, l2Seq_norm_sq_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  change ‖(Real.sqrt (R.piWeight K n) : ℂ)‖ ^ 2 = R.piWeight K n
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (R.piWeight_pos K n).le]

end WeightedSpace

end BirthDeathRates

end Papers.arxiv_2204_10748

end
