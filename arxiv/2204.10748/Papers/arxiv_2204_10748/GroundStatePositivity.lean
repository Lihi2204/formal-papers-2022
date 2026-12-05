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

public import Papers.arxiv_2204_10748.Defs
public import Papers.arxiv_2204_10748.DiscreteDirichlet
public import Papers.arxiv_2204_10748.DiscreteSpectrum
public import Papers.arxiv_2204_10748.MaximumPrinciple

import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Ground-State Strict Positivity, QSD Measure, and Spectral Killed Semigroup

This module formalizes the ground-state spectral properties of the killed birth-and-death
generator $L_K$ on $\ell^2(\pi^{(K)})$, the quasi-stationary probability measure $\nu^{(K)}$, and
the spectral definition of the killed semigroup $(S_t^{(K)})_{t \ge 0}$ on $L^2(\pi^{(K)})$ from
Section 1.3 (lines 299–312) of Chazottes–Collet–Méléard (`arXiv:2204.10748`):

* Strict positivity of the ground-state eigenfunctions $\phi_0^{(K)}$ (`phiVec_zero_re_pos`) and
  $\psi_0^{(K)}$ (`psiVec_zero_re_pos`);
* Domain membership and action of $L_K$ on the constant function $\mathbf{1}$
  (`constOnePi_mem_opLK_domain`, `toFunPi_opLK_constOnePi`), positivity of
  $\langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}}$ (`inner_psiVec_zero_constOnePi_pos`),
  and the boundary flux identity
  $\psi_0^{(K)}(1) = \rho_0^{(K)} \langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}}$
  (`psiVec_zero_one_eq_rho_mul_inner`);
* Strict monotonicity of $\psi_0^{(K)}$ on $\mathbb{Z}_{>0}$ (`psiVec_zero_strictMono`) and
  uniform two-sided bounds $D^{-1} \le \psi_0^{(K)}(n) \le D$ (`exists_psiVec_zero_bounds`);
* The quasi-stationary probability distribution $\nu^{(K)}$ (`qsdWeight`, `qsdMeasure`,
  `isProbabilityMeasure_qsdMeasure`) and the self-adjoint $C_0$-semigroup $(S_t^{(K)})_{t \ge 0}$
  on $L^2(\pi^{(K)}; \mathbb{C})$ (`killedSemigroupOp`, `killedSemigroupOp_psiVec`,
  `killedSemigroupOp_zero`, `killedSemigroupOp_add`, `killedSemigroupOp_isSelfAdjoint`,
  `killedSemigroupOp_norm_le`, `tendsto_killedSemigroupOp_zero`).

## Main declarations

* `Papers.«arxiv-2204.10748».BirthDeathRates.phiVec_zero_re_pos`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.psiVec_zero_re_pos`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.constOnePi_mem_opLK_domain`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.inner_psiVec_zero_constOnePi_pos`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.psiVec_zero_one_eq_rho_mul_inner`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.psiVec_zero_strictMono`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.exists_psiVec_zero_bounds`: ground-state positivity,
  monotonicity, and uniform bounds.
* `Papers.«arxiv-2204.10748».BirthDeathRates.qsdWeight`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.qsdMeasure`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.isProbabilityMeasure_qsdMeasure`: quasi-stationary
  probability measure $\nu^{(K)}$.
* `Papers.«arxiv-2204.10748».BirthDeathRates.killedSemigroupOp`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.killedSemigroupOp_psiVec`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.killedSemigroupOp_zero`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.killedSemigroupOp_add`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.killedSemigroupOp_isSelfAdjoint`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.killedSemigroupOp_norm_le`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.tendsto_killedSemigroupOp_zero`: spectral killed
  semigroup $(S_t^{(K)})_{t \ge 0}$ on $L^2(\pi^{(K)})$.
* `Papers.«arxiv-2204.10748».BirthDeathRates.relaxation_to_qsd`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.relaxation_to_qsd_integral`: exponential relaxation to
  $\nu^{(K)}$ in $L^2(\pi^{(K)})$.

## Source correspondence

* Section 1.3 (lines 299–312): `BirthDeathRates.phiVec_zero_re_pos`,
  `BirthDeathRates.psiVec_zero_re_pos`, `BirthDeathRates.psiVec_zero_strictMono`,
  `BirthDeathRates.exists_psiVec_zero_bounds`, `BirthDeathRates.qsdWeight`,
  `BirthDeathRates.qsdMeasure`, `BirthDeathRates.isProbabilityMeasure_qsdMeasure`,
  `BirthDeathRates.killedSemigroupOp`.
* Section 1.4 (line 417): `BirthDeathRates.relaxation_to_qsd`,
  `BirthDeathRates.relaxation_to_qsd_integral`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace LinearPMap NNReal
open scoped Papers.arxiv_2204_10748

namespace Papers.arxiv_2204_10748

section LocalHelpers

private def pnatOfNatG (k : ℕ) : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩

private def natEquivPNatG : ℕ ≃ ℕ+ where
  toFun := pnatOfNatG
  invFun n := (n : ℕ) - 1
  left_inv k := by simp [pnatOfNatG]
  right_inv n := PNat.eq (by
    change ((n : ℕ) - 1) + 1 = (n : ℕ)
    exact Nat.sub_add_cancel n.pos)

private lemma pnatOfNatG_zero : pnatOfNatG 0 = 1 := rfl
private lemma pnatOfNatG_succ (k : ℕ) : pnatOfNatG (k + 1) = pnatOfNatG k + 1 := PNat.eq rfl

private lemma one_lt_pnatOfNatG_succ (k : ℕ) : (1 : ℕ+) < pnatOfNatG (k + 1) := by
  change 1 < k + 2; omega

private lemma pnat_sub_one_valG {n : ℕ+} (hn : 1 < n) : ((n - 1 : ℕ+) : ℕ) = (n : ℕ) - 1 := by
  simp [PNat.sub_coe, hn]

private lemma pnatOfNatG_succ_sub_one (k : ℕ) : pnatOfNatG (k + 1) - 1 = pnatOfNatG k := by
  apply PNat.eq
  rw [pnat_sub_one_valG (one_lt_pnatOfNatG_succ k)]
  change (k + 2) - 1 = k + 1
  omega

private lemma pnat_add_one_sub_oneG (n : ℕ+) : (n + 1) - 1 = n := by
  apply PNat.eq
  have h1 : (1 : ℕ+) < n + 1 := by change 1 < (n : ℕ) + 1; exact Nat.lt_succ_of_le n.pos
  rw [pnat_sub_one_valG h1]; change ((n : ℕ) + 1) - 1 = (n : ℕ); omega

private lemma tsum_pnat_eq_tsum_natG {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : ℕ+ → E) : ∑' n : ℕ+, f n = ∑' k : ℕ, f (pnatOfNatG k) :=
  (natEquivPNatG.tsum_eq f).symm

private lemma summable_pnat_iff_natG {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℕ+ → E} : Summable f ↔ Summable (fun k : ℕ ↦ f (pnatOfNatG k)) :=
  (natEquivPNatG.summable_iff (f := f)).symm

private lemma memℓp_two_iff_summable_norm_sqG {f : ℕ+ → ℂ} :
    Memℓp f 2 ↔ Summable (fun n : ℕ+ ↦ ‖f n‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma l2Seq_norm_sq_eq_tsumG (v : l2Seq) : ‖v‖ ^ 2 = ∑' n : ℕ+, ‖v n‖ ^ 2 := by
  have h := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v).tsum_eq
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h.symm

private lemma complex_inner_eqG (z w : ℂ) : ⟪z, w⟫_ℂ = starRingEnd ℂ z * w := by
  rw [RCLike.inner_apply, mul_comm]

private lemma norm_sq_eq_re_conj_mulG (z : ℂ) : ‖z‖ ^ 2 = (starRingEnd ℂ z * z).re := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Coordinatewise modulus `n ↦ (‖v n‖ : ℂ)` in `l2Seq`. -/
private def absSeq (v : l2Seq) : l2Seq :=
  ⟨fun n ↦ (‖v n‖ : ℂ), by
    change Memℓp (fun n : ℕ+ ↦ (‖v n‖ : ℂ)) 2
    rw [memℓp_two_iff_summable_norm_sqG]
    refine (memℓp_two_iff_summable_norm_sqG.mp (lp.memℓp v)).congr fun n ↦ ?_
    simp [Complex.norm_real]⟩

private lemma absSeq_apply (v : l2Seq) (n : ℕ+) : absSeq v n = (‖v n‖ : ℂ) := rfl

private lemma norm_absSeq (v : l2Seq) : ‖absSeq v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l2Seq_norm_sq_eq_tsumG, l2Seq_norm_sq_eq_tsumG]
  refine tsum_congr fun n ↦ ?_
  simp [absSeq_apply, Complex.norm_real]

private lemma norm_absSeq_sub_le (u v : l2Seq) : ‖absSeq u - absSeq v‖ ≤ ‖u - v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l2Seq_norm_sq_eq_tsumG, l2Seq_norm_sq_eq_tsumG]
  have hu := memℓp_two_iff_summable_norm_sqG.mp (lp.memℓp (absSeq u - absSeq v))
  have hv := memℓp_two_iff_summable_norm_sqG.mp (lp.memℓp (u - v))
  refine hu.tsum_le_tsum (fun n ↦ ?_) hv
  simp only [lp.coeFn_sub, Pi.sub_apply, absSeq_apply, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (u n) (v n)) 2

private lemma absSeq_mem_c00 {v : l2Seq} (hv : v ∈ c00Submodule) : absSeq v ∈ c00Submodule := by
  rw [mem_c00Submodule_iff] at hv ⊢
  refine hv.subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, absSeq_apply, ne_eq, Complex.ofReal_eq_zero, norm_eq_zero] at hn ⊢
  exact hn

end LocalHelpers

namespace BirthDeathRates

variable (R : BirthDeathRates)

/-- **Strict positivity of the ground state $\phi_0^{(K)}$** on $\ell^2(\mathbb{Z}_{>0})$. -/
theorem phiVec_zero_re_pos (K : ℕ+) (n : ℕ+) : 0 < (R.phiVec K 0 n).re := by
  set φ : l2Seq := R.phiVec K 0
  have hφ_dom : φ ∈ (R.calLK K).domain := R.phiVec_mem_calLK_domain K 0
  have hφ_eig : R.calLK K ⟨φ, hφ_dom⟩ = (-(R.rhoSeq K 0) : ℂ) • φ := R.calLK_phiVec K 0
  have hcl : (R.calLKCore K).IsClosable := (R.calLKCore_isEssentiallySelfAdjoint K).isClosable
  have hφ_mem : (φ, R.calLK K ⟨φ, hφ_dom⟩) ∈
      _root_.closure ((R.calLKCore K).graph : Set (l2Seq × l2Seq)) := by
    rw [← Submodule.topologicalClosure_coe, hcl.graph_closure_eq_closure_graph, ← R.calLK_def K]
    exact (R.calLK K).mem_graph ⟨φ, hφ_dom⟩
  obtain ⟨p, hp_mem, hp_tend⟩ := mem_closure_iff_seq_limit.mp hφ_mem
  have hdom_seq : ∀ m : ℕ, ∃ u : (R.calLKCore K).domain,
      (u : l2Seq) = (p m).1 ∧ R.calLKCore K u = (p m).2 := fun m ↦
    (R.calLKCore K).mem_graph_iff.mp (hp_mem m)
  choose u hu1 hu2 using hdom_seq
  have hu_tend : Tendsto (fun m : ℕ ↦ (u m : l2Seq)) atTop (𝓝 φ) :=
    (continuous_fst.continuousAt.tendsto.comp hp_tend).congr fun m ↦ (hu1 m).symm
  have hLu_tend : Tendsto (fun m : ℕ ↦ R.calLKCore K (u m)) atTop (𝓝 (R.calLK K ⟨φ, hφ_dom⟩)) :=
    (continuous_snd.continuousAt.tendsto.comp hp_tend).congr fun m ↦ (hu2 m).symm
  have hdom_eq : (R.calLKCore K).domain = c00Submodule := R.calLKCore_domain K
  have hu_c00 : ∀ m : ℕ, (u m : l2Seq) ∈ c00Submodule := fun m ↦
    (SetLike.ext_iff.mp hdom_eq _).mp (u m).2
  let v : ℕ → (R.calLKCore K).domain := fun m ↦
    ⟨absSeq (u m : l2Seq), (SetLike.ext_iff.mp hdom_eq _).mpr (absSeq_mem_c00 (hu_c00 m))⟩
  have hv_tend : Tendsto (fun m : ℕ ↦ (v m : l2Seq)) atTop (𝓝 (absSeq φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hu_tend ⊢
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ norm_absSeq_sub_le _ _) hu_tend
  have hquad_le : ∀ m : ℕ,
      (-⟪(v m : l2Seq), R.calLKCore K (v m)⟫_ℂ).re ≤
        (-⟪(u m : l2Seq), R.calLKCore K (u m)⟫_ℂ).re := fun m ↦ by
    rw [R.neg_re_inner_calLKCore_eq_dirichlet K (v m),
      R.neg_re_inner_calLKCore_eq_dirichlet K (u m)]
    have h1 : (∑' k : ℕ+, Real.sqrt (R.lambdaRate K k * R.muRate K (k + 1)) *
        ‖(v m : l2Seq) (k + 1) - (v m : l2Seq) k‖ ^ 2) ≤
        ∑' k : ℕ+, Real.sqrt (R.lambdaRate K k * R.muRate K (k + 1)) *
          ‖(u m : l2Seq) (k + 1) - (u m : l2Seq) k‖ ^ 2 := by
      obtain ⟨N, hN⟩ := exists_eq_zero_of_gt_of_mem_c00Submodule (hu_c00 m)
      have hsum_u : Summable (fun k : ℕ+ ↦ Real.sqrt (R.lambdaRate K k * R.muRate K (k + 1)) *
          ‖(u m : l2Seq) (k + 1) - (u m : l2Seq) k‖ ^ 2) := by
        refine summable_of_ne_finset_zero (s := (Finset.range N).image pnatOfNatG) fun k hk ↦ ?_
        have hgt : N < (k : ℕ) := by
          by_contra hle; push Not at hle
          refine hk (Finset.mem_image.mpr
            ⟨(k : ℕ) - 1, Finset.mem_range.mpr (by have := k.pos; omega),
              PNat.eq (by change ((k : ℕ) - 1) + 1 = (k : ℕ); exact Nat.sub_add_cancel k.pos)⟩)
        rw [hN k hgt, hN (k + 1) (by change N < (k : ℕ) + 1; omega)]; simp
      have hsum_v : Summable (fun k : ℕ+ ↦ Real.sqrt (R.lambdaRate K k * R.muRate K (k + 1)) *
          ‖(v m : l2Seq) (k + 1) - (v m : l2Seq) k‖ ^ 2) := by
        refine summable_of_ne_finset_zero (s := (Finset.range N).image pnatOfNatG) fun k hk ↦ ?_
        have hgt : N < (k : ℕ) := by
          by_contra hle; push Not at hle
          refine hk (Finset.mem_image.mpr
            ⟨(k : ℕ) - 1, Finset.mem_range.mpr (by have := k.pos; omega),
              PNat.eq (by change ((k : ℕ) - 1) + 1 = (k : ℕ); exact Nat.sub_add_cancel k.pos)⟩)
        change Real.sqrt _ * ‖(‖(u m : l2Seq) (k + 1)‖ : ℂ) - (‖(u m : l2Seq) k‖ : ℂ)‖ ^ 2 = 0
        rw [hN k hgt, hN (k + 1) (by change N < (k : ℕ) + 1; omega)]; simp
      refine hsum_v.tsum_le_tsum (fun k ↦ ?_) hsum_u
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      change ‖(‖(u m : l2Seq) (k + 1)‖ : ℂ) - (‖(u m : l2Seq) k‖ : ℂ)‖ ^ 2 ≤ _
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
    have h2 : (∑' k : ℕ+, R.potentialV K k * ‖(v m : l2Seq) k‖ ^ 2) =
        ∑' k : ℕ+, R.potentialV K k * ‖(u m : l2Seq) k‖ ^ 2 := by
      refine tsum_congr fun k ↦ ?_
      change R.potentialV K k * ‖(‖(u m : l2Seq) k‖ : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    linarith
  have hspectral : ∀ (w : (R.calLKCore K).domain) (j : ℕ), 1 ≤ j →
      R.rhoSeq K 0 * ‖(w : l2Seq)‖ ^ 2 +
        (R.rhoSeq K j - R.rhoSeq K 0) * ‖⟪R.phiVec K j, (w : l2Seq)⟫_ℂ‖ ^ 2 ≤
        (-⟪(w : l2Seq), R.calLKCore K w⟫_ℂ).re := by
    intro w j hj
    let wd : (R.calLK K).domain := ⟨(w : l2Seq), (R.calLKCore_le_calLK K).1 w.2⟩
    have hLw : R.calLK K wd = R.calLKCore K w :=
      ((R.calLKCore_le_calLK K).2 (rfl : (w : l2Seq) = (wd : l2Seq))).symm
    have hcoeff : ∀ k : ℕ, ((R.phiBasis K).repr (R.calLKCore K w)) k =
        (-(R.rhoSeq K k) : ℂ) * ((R.phiBasis K).repr (w : l2Seq)) k := fun k ↦ by
      rw [← hLw, HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, R.phiBasis_apply,
        ← (R.isSelfAdjoint_calLK K).isFormalAdjoint
          ⟨R.phiVec K k, R.phiVec_mem_calLK_domain K k⟩ wd,
        R.calLK_phiVec K k, inner_smul_left, map_neg, Complex.conj_ofReal]
    have hhas1 := (lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : ℕ ↦ ℂ) ((R.phiBasis K).repr (w : l2Seq))
      ((R.phiBasis K).repr (R.calLKCore K w))).map Complex.reCLM Complex.reCLM.continuous
    rw [(R.phiBasis K).repr.inner_map_map] at hhas1
    have hterm1 : ∀ k : ℕ,
        -(Complex.reCLM ⟪((R.phiBasis K).repr (w : l2Seq)) k,
            ((R.phiBasis K).repr (R.calLKCore K w)) k⟫_ℂ) =
        R.rhoSeq K k * ‖((R.phiBasis K).repr (w : l2Seq)) k‖ ^ 2 := fun k ↦ by
      change -(⟪((R.phiBasis K).repr (w : l2Seq)) k,
        ((R.phiBasis K).repr (R.calLKCore K w)) k⟫_ℂ).re = _
      rw [hcoeff k, complex_inner_eqG, mul_comm (starRingEnd ℂ _), mul_assoc, ← Complex.ofReal_neg,
        Complex.re_ofReal_mul, mul_comm _ (starRingEnd ℂ _), norm_sq_eq_re_conj_mulG]
      ring
    have hhas1_neg : HasSum (fun k : ℕ ↦ R.rhoSeq K k * ‖((R.phiBasis K).repr (w : l2Seq)) k‖ ^ 2)
        (-Complex.reCLM ⟪(w : l2Seq), R.calLKCore K w⟫_ℂ) :=
      hhas1.neg.congr fun s ↦ Finset.sum_congr rfl fun k _ ↦ hterm1 k
    have hinner_eq : (-⟪(w : l2Seq), R.calLKCore K w⟫_ℂ).re =
        ∑' k : ℕ, R.rhoSeq K k * ‖((R.phiBasis K).repr (w : l2Seq)) k‖ ^ 2 :=
      hhas1_neg.tsum_eq.symm
    have hsum1 : Summable (fun k : ℕ ↦ R.rhoSeq K k * ‖((R.phiBasis K).repr (w : l2Seq)) k‖ ^ 2) :=
      hhas1_neg.summable
    have hhas0 := (lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : ℕ ↦ ℂ) ((R.phiBasis K).repr (w : l2Seq))
      ((R.phiBasis K).repr (w : l2Seq))).map Complex.reCLM Complex.reCLM.continuous
    rw [(R.phiBasis K).repr.inner_map_map] at hhas0
    have hself : (⟪(w : l2Seq), (w : l2Seq)⟫_ℂ).re = ‖(w : l2Seq)‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (w : l2Seq)).symm
    change HasSum (fun i : ℕ ↦
      (⟪((R.phiBasis K).repr (w : l2Seq)) i, ((R.phiBasis K).repr (w : l2Seq)) i⟫_ℂ).re)
      (⟪(w : l2Seq), (w : l2Seq)⟫_ℂ).re at hhas0
    rw [hself] at hhas0
    have hnorm_eq : ‖(w : l2Seq)‖ ^ 2 = ∑' k : ℕ, ‖((R.phiBasis K).repr (w : l2Seq)) k‖ ^ 2 := by
      refine hhas0.tsum_eq.symm.trans (tsum_congr fun k ↦ ?_)
      rw [complex_inner_eqG, norm_sq_eq_re_conj_mulG]
    have hsum0 : Summable (fun k : ℕ ↦ R.rhoSeq K 0 * ‖((R.phiBasis K).repr (w : l2Seq)) k‖ ^ 2) :=
      (hhas0.summable.congr fun k ↦ by
        rw [complex_inner_eqG, norm_sq_eq_re_conj_mulG]).mul_left _
    have hdiff_sum : Summable (fun k : ℕ ↦
        (R.rhoSeq K k - R.rhoSeq K 0) * ‖((R.phiBasis K).repr (w : l2Seq)) k‖ ^ 2) :=
      (hsum1.sub hsum0).congr fun k ↦ by ring
    have hle_j : (R.rhoSeq K j - R.rhoSeq K 0) * ‖((R.phiBasis K).repr (w : l2Seq)) j‖ ^ 2 ≤
        ∑' k : ℕ, (R.rhoSeq K k - R.rhoSeq K 0) * ‖((R.phiBasis K).repr (w : l2Seq)) k‖ ^ 2 :=
      hdiff_sum.le_tsum j fun k _ ↦ mul_nonneg
        (sub_nonneg.mpr ((R.rhoSeq_strictMono K).monotone (Nat.zero_le k))) (sq_nonneg _)
    rw [HilbertBasis.repr_apply_apply, R.phiBasis_apply] at hle_j
    have hsum_split : (∑' k : ℕ, R.rhoSeq K 0 * ‖((R.phiBasis K).repr (w : l2Seq)) k‖ ^ 2) +
        (∑' k : ℕ, (R.rhoSeq K k - R.rhoSeq K 0) * ‖((R.phiBasis K).repr (w : l2Seq)) k‖ ^ 2) =
        ∑' k : ℕ, R.rhoSeq K k * ‖((R.phiBasis K).repr (w : l2Seq)) k‖ ^ 2 :=
      (hsum0.tsum_add hdiff_sum).symm.trans (tsum_congr fun k ↦ by ring)
    rw [hinner_eq, hnorm_eq, ← tsum_mul_left]
    linarith
  have horth_abs : ∀ j : ℕ, 1 ≤ j → ⟪R.phiVec K j, absSeq φ⟫_ℂ = 0 := by
    intro j hj
    have hL : Tendsto (fun m : ℕ ↦ R.rhoSeq K 0 * ‖(v m : l2Seq)‖ ^ 2 +
        (R.rhoSeq K j - R.rhoSeq K 0) * ‖⟪R.phiVec K j, (v m : l2Seq)⟫_ℂ‖ ^ 2)
        atTop (𝓝 (R.rhoSeq K 0 * ‖absSeq φ‖ ^ 2 +
          (R.rhoSeq K j - R.rhoSeq K 0) * ‖⟪R.phiVec K j, absSeq φ⟫_ℂ‖ ^ 2)) :=
      (((hv_tend.norm).pow 2).const_mul _).add
        ((((tendsto_const_nhds.inner hv_tend).norm).pow 2).const_mul _)
    have hR : Tendsto (fun m : ℕ ↦ (-⟪(u m : l2Seq), R.calLKCore K (u m)⟫_ℂ).re)
        atTop (𝓝 (-⟪φ, R.calLK K ⟨φ, hφ_dom⟩⟫_ℂ).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp ((hu_tend.inner hLu_tend).neg)
    have hle := le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun m ↦
      (hspectral (v m) j hj).trans (hquad_le m))
    have hself_φ : (⟪φ, φ⟫_ℂ).re = 1 := by
      have h1 : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := by
        simpa only [RCLike.re_to_complex] using
          (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) φ).symm
      rw [h1, R.norm_phiVec K 0, one_pow]
    have hR_val : (-⟪φ, R.calLK K ⟨φ, hφ_dom⟩⟫_ℂ).re = R.rhoSeq K 0 := by
      rw [hφ_eig, inner_smul_right, Complex.neg_re, neg_mul, Complex.neg_re,
        Complex.re_ofReal_mul, hself_φ]
      ring
    rw [norm_absSeq, R.norm_phiVec K 0, hR_val] at hle
    have hgap : 0 < R.rhoSeq K j - R.rhoSeq K 0 :=
      sub_pos.mpr ((R.rhoSeq_strictMono K) (Nat.pos_of_ne_zero (by omega)))
    have hsq0 : ‖⟪R.phiVec K j, absSeq φ⟫_ℂ‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖⟪R.phiVec K j, absSeq φ⟫_ℂ‖]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq0)
  have habs_eq_smul : absSeq φ = (⟪φ, absSeq φ⟫_ℂ) • φ := by
    apply (R.phiBasis K).repr.injective
    ext j
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, R.phiBasis_apply]
    cases j with
    | zero => simp [φ]
    | succ k =>
      have horth0 : ⟪R.phiVec K (k + 1), φ⟫_ℂ = 0 := by
        rw [← R.phiBasis_apply K (k + 1)]; dsimp only [φ]; rw [← R.phiBasis_apply K 0]
        exact (R.phiBasis K).orthonormal.2 (Nat.succ_ne_zero k)
      rw [horth_abs (k + 1) (by omega), horth0, mul_zero]
  have h1_pos : 0 < (φ 1).re := R.phiVec_one_re_pos K 0
  have h1_im : (φ 1).im = 0 := R.phiVec_im_eq_zero K 0 1
  have habs1 : absSeq φ 1 = φ 1 := by
    rw [absSeq_apply]
    have hnorm1 : ‖φ 1‖ = (φ 1).re := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        h1_im, mul_zero, add_zero, ← sq, Real.sqrt_sq h1_pos.le]
    rw [hnorm1]
    exact Complex.ext rfl h1_im.symm
  have hc_one : ⟪φ, absSeq φ⟫_ℂ = 1 := by
    have h1 := congrArg (fun w : l2Seq ↦ w 1) habs_eq_smul
    rw [habs1, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
    have hne : φ 1 ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at h1_pos; linarith
    exact mul_right_cancel₀ hne (h1.symm.trans (one_mul _).symm)
  have habs_eq : absSeq φ = φ := by rw [habs_eq_smul, hc_one, one_smul]
  have hnonneg : ∀ m : ℕ+, 0 ≤ (φ m).re := fun m ↦ by
    have hm := congrArg (fun w : l2Seq ↦ (w m).re) habs_eq
    rw [absSeq_apply, Complex.ofReal_re] at hm
    exact hm ▸ norm_nonneg _
  by_contra hnot
  push Not at hnot
  have hzero_n : (φ n).re = 0 := le_antisymm hnot (hnonneg n)
  have h1_ne : n ≠ 1 := fun h1 ↦ by rw [h1] at hzero_n; linarith
  have hgt1 : 1 < n := lt_of_le_of_ne n.pos (Ne.symm h1_ne)
  have hpt : R.formalLK K (fun m ↦ φ m) n = (-(R.rhoSeq K 0) : ℂ) * φ n := by
    have hm := congrArg (fun w : l2Seq ↦ w n) hφ_eig
    simpa only [R.calLK_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using hm
  have hre_pt := congrArg Complex.re hpt
  rw [R.formalLK_of_one_lt K _ hgt1] at hre_pt
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul] at hre_pt
  rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, hzero_n] at hre_pt
  simp only [mul_zero, sub_zero, neg_zero] at hre_pt
  have hpred_zero : (φ (n - 1)).re = 0 := by
    have hc1 : 0 < Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) :=
      Real.sqrt_pos.mpr (mul_pos (R.lambdaRate_pos K n) (R.muRate_pos K (n + 1)))
    have hc2 : 0 < Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) :=
      Real.sqrt_pos.mpr (mul_pos (R.lambdaRate_pos K (n - 1)) (R.muRate_pos K n))
    have hnn1 := hnonneg (n + 1)
    have hnn2 := hnonneg (n - 1)
    nlinarith
  have hφ_n : φ n = 0 := Complex.ext hzero_n (R.phiVec_im_eq_zero K 0 n)
  have hφ_pred : φ (n - 1) = 0 := Complex.ext hpred_zero (R.phiVec_im_eq_zero K 0 (n - 1))
  have hdown : ∀ d : ℕ, d ≤ (n : ℕ) - 1 → φ (pnatOfNatG ((n : ℕ) - 1 - d)) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      match d with
      | 0 =>
        have hpn : pnatOfNatG ((n : ℕ) - 1 - 0) = n :=
          PNat.eq (by change ((n : ℕ) - 1 - 0) + 1 = (n : ℕ); have := n.pos; omega)
        rw [hpn]; exact hφ_n
      | 1 =>
        have hpn : pnatOfNatG ((n : ℕ) - 1 - 1) = n - 1 :=
          PNat.eq (by
            rw [pnat_sub_one_valG hgt1]
            change ((n : ℕ) - 1 - 1) + 1 = (n : ℕ) - 1
            have := (show 2 ≤ (n : ℕ) from hgt1); omega)
        rw [hpn]; exact hφ_pred
      | d + 2 =>
        let k : ℕ := (n : ℕ) - 1 - (d + 2)
        have hk1 : pnatOfNatG (k + 1) = pnatOfNatG ((n : ℕ) - 1 - (d + 1)) :=
          PNat.eq (by change (k + 1) + 1 = ((n : ℕ) - 1 - (d + 1)) + 1; dsimp only [k]; omega)
        have hk2 : pnatOfNatG (k + 2) = pnatOfNatG ((n : ℕ) - 1 - d) :=
          PNat.eq (by change (k + 2) + 1 = ((n : ℕ) - 1 - d) + 1; dsimp only [k]; omega)
        have hstep : R.formalLK K (fun m ↦ φ m) (pnatOfNatG (k + 1)) =
            (-(R.rhoSeq K 0) : ℂ) * φ (pnatOfNatG (k + 1)) := by
          have hm := congrArg (fun w : l2Seq ↦ w (pnatOfNatG (k + 1))) hφ_eig
          simpa only [R.calLK_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using hm
        rw [R.formalLK_of_one_lt K _ (one_lt_pnatOfNatG_succ k), pnatOfNatG_succ_sub_one,
          ← pnatOfNatG_succ, hk1, hk2, ih (d + 1) (by omega) (by omega),
          ih d (by omega) (by omega)] at hstep
        simp only [mul_zero, zero_add, sub_zero] at hstep
        exact (mul_eq_zero.mp hstep).resolve_left (Complex.ofReal_ne_zero.mpr
          (Real.sqrt_pos.mpr (mul_pos (R.lambdaRate_pos K _) (R.muRate_pos K _))).ne')
  have h1 := hdown ((n : ℕ) - 1) le_rfl
  have hp1 : pnatOfNatG ((n : ℕ) - 1 - ((n : ℕ) - 1)) = 1 :=
    PNat.eq (by change ((n : ℕ) - 1 - ((n : ℕ) - 1)) + 1 = 1; omega)
  rw [hp1] at h1
  rw [h1, Complex.zero_re] at h1_pos
  linarith

/-- **Strict positivity of the weighted ground state $\psi_0^{(K)}$** in $L^2(\pi^{(K)})$. -/
theorem psiVec_zero_re_pos (K : ℕ+) (n : ℕ+) : 0 < (R.toFunPi K (R.psiVec K 0) n).re := by
  rw [R.toFunPi_psiVec, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (R.piWeight_pos K n)))
    (R.phiVec_zero_re_pos K n)

/-- The constant-one vector `R.constOnePi K` belongs to `(R.opLK K).domain`. -/
theorem constOnePi_mem_opLK_domain (K : ℕ+) : R.constOnePi K ∈ (R.opLK K).domain := by
  rw [R.opLK_def K, LinearPMap.mem_unitaryConj_domain_iff, R.mem_calLK_domain_iff,
    memℓp_two_iff_summable_norm_sqG]
  have hfun : R.formalLK K (fun n ↦ ((R.piSqrtEquiv K).symm (R.constOnePi K)) n) =
      fun n : ℕ+ ↦ if n = 1 then
        -((Real.sqrt (R.piWeight K 1) * R.muRate K 1 : ℝ) : ℂ) else 0 := by
    ext n
    have h1 : (fun m : ℕ+ ↦ ((R.piSqrtEquiv K).symm (R.constOnePi K)) m) =
        fun m : ℕ+ ↦ (Real.sqrt (R.piWeight K m) : ℂ) * (1 : ℂ) := by
      ext m; rw [R.piSqrtEquiv_symm_apply_eq_toFunPi, R.toFunPi_constOnePi]
    rw [h1, R.formalLK_sqrt_piWeight_mul]
    by_cases hn : n = 1
    · subst hn; simp [R.formalLKB_one, Complex.ofReal_mul]
    · have hgt : 1 < n := lt_of_le_of_ne n.pos (Ne.symm hn)
      simp [hn, R.formalLKB_of_one_lt K _ hgt]
  rw [hfun]
  refine summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_
  rw [Finset.mem_singleton] at hn
  simp [hn]

/-- Pointwise action of $L_K$ on $\mathbf{1}$:
$(L_K \mathbf{1})(n) = -\mu_1^{(K)} \delta_{n, 1}$. -/
theorem toFunPi_opLK_constOnePi (K : ℕ+) (n : ℕ+) :
    R.toFunPi K (R.opLK K ⟨R.constOnePi K, R.constOnePi_mem_opLK_domain K⟩) n =
      if n = 1 then -(R.muRate K 1 : ℂ) else 0 := by
  rw [R.toFunPi_opLK]
  have hfun : R.toFunPi K (R.constOnePi K) = fun _ ↦ (1 : ℂ) := funext (R.toFunPi_constOnePi K)
  rw [hfun]
  by_cases hn : n = 1
  · subst hn; simp [R.formalLKB_one]
  · have hgt : 1 < n := lt_of_le_of_ne n.pos (Ne.symm hn)
    simp [hn, R.formalLKB_of_one_lt K _ hgt]

/-- Modulus of the ground state $\psi_0^{(K)}$ equals its real part. -/
theorem norm_toFunPi_psiVec_zero (K : ℕ+) (n : ℕ+) :
    ‖R.toFunPi K (R.psiVec K 0) n‖ = (R.toFunPi K (R.psiVec K 0) n).re := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    R.toFunPi_psiVec_im_eq_zero, mul_zero, add_zero, ← sq,
    Real.sqrt_sq (R.psiVec_zero_re_pos K n).le]

/-- Summability of $\pi_n^{(K)} \overline{f(n)} g(n)$ for $f, g \in L^2(\pi^{(K)})$. -/
theorem summable_piWeight_mul_conj_mul (K : ℕ+) (f g : Lp ℂ 2 (R.piMeasure K)) :
    Summable (fun n : ℕ+ ↦ (R.piWeight K n : ℂ) *
      starRingEnd ℂ (R.toFunPi K f n) * R.toFunPi K g n) := by
  have h := (lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : ℕ+ ↦ ℂ) ((R.piSqrtEquiv K).symm f)
    ((R.piSqrtEquiv K).symm g)).summable
  refine h.congr fun n ↦ ?_
  rw [R.piSqrtEquiv_symm_apply_eq_toFunPi, R.piSqrtEquiv_symm_apply_eq_toFunPi,
    complex_inner_eqG, map_mul, Complex.conj_ofReal]
  have hsq : (Real.sqrt (R.piWeight K n) : ℂ) * (Real.sqrt (R.piWeight K n) : ℂ) =
      (R.piWeight K n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (R.piWeight_pos K n).le]
  linear_combination starRingEnd ℂ (R.toFunPi K f n) * R.toFunPi K g n * hsq

/-- Summability of $\pi_n^{(K)} \psi_0^{(K)}(n)$ over $n \in \mathbb{Z}_{>0}$. -/
theorem summable_piWeight_mul_psiVec_zero (K : ℕ+) :
    Summable (fun n : ℕ+ ↦ R.piWeight K n * (R.toFunPi K (R.psiVec K 0) n).re) := by
  have h := (R.summable_piWeight_mul_conj_mul K (R.psiVec K 0) (R.constOnePi K)).norm
  refine h.congr fun n ↦ ?_
  rw [R.toFunPi_constOnePi, mul_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (R.piWeight_pos K n).le, RCLike.norm_conj, R.norm_toFunPi_psiVec_zero]

/-- Imaginary part of $\langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}}$ vanishes. -/
theorem inner_psiVec_zero_constOnePi_im (K : ℕ+) :
    (⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).im = 0 := by
  rw [R.inner_piMeasure_eq_tsum K]
  have hsum := R.summable_piWeight_mul_conj_mul K (R.psiVec K 0) (R.constOnePi K)
  rw [Complex.im_tsum hsum]
  convert tsum_zero with n
  rw [R.toFunPi_constOnePi, mul_one, Complex.im_ofReal_mul, Complex.conj_im,
    R.toFunPi_psiVec_im_eq_zero, neg_zero, mul_zero]

/-- Positivity of $\langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}} > 0$. -/
theorem inner_psiVec_zero_constOnePi_pos (K : ℕ+) :
    0 < (⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re := by
  rw [R.inner_piMeasure_eq_tsum K]
  have hsum := R.summable_piWeight_mul_conj_mul K (R.psiVec K 0) (R.constOnePi K)
  rw [Complex.re_tsum hsum]
  have hre : (fun n : ℕ+ ↦ ((R.piWeight K n : ℂ) *
      starRingEnd ℂ (R.toFunPi K (R.psiVec K 0) n) * R.toFunPi K (R.constOnePi K) n).re) =
      fun n : ℕ+ ↦ R.piWeight K n * (R.toFunPi K (R.psiVec K 0) n).re := by
    ext n; simp
  rw [hre]
  have hpos1 : 0 < R.piWeight K 1 * (R.toFunPi K (R.psiVec K 0) 1).re :=
    mul_pos (R.piWeight_pos K 1) (R.psiVec_zero_re_pos K 1)
  exact lt_of_lt_of_le hpos1 ((R.summable_piWeight_mul_psiVec_zero K).le_tsum 1 fun n _ ↦
    mul_nonneg (R.piWeight_pos K n).le (R.psiVec_zero_re_pos K n).le)

/-- Identity $\psi_0^{(K)}(1) = \rho_0^{(K)} \langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}}$
obtained from $-\rho_0^{(K)} \langle \psi_0^{(K)}, \mathbf{1} \rangle = \langle L_K \psi_0^{(K)},
\mathbf{1} \rangle = \langle \psi_0^{(K)}, L_K \mathbf{1} \rangle = -\psi_0^{(K)}(1)$. -/
theorem psiVec_zero_one_eq_rho_mul_inner (K : ℕ+) :
    (R.toFunPi K (R.psiVec K 0) 1).re =
      R.rhoSeq K 0 * (⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re := by
  have hsym := (R.isSelfAdjoint_opLK K).isFormalAdjoint
    ⟨R.psiVec K 0, R.psiVec_mem_opLK_domain K 0⟩
    ⟨R.constOnePi K, R.constOnePi_mem_opLK_domain K⟩
  rw [R.opLK_psiVec K 0, inner_smul_left, map_neg, Complex.conj_ofReal] at hsym
  have hR : ⟪R.psiVec K 0, R.opLK K ⟨R.constOnePi K, R.constOnePi_mem_opLK_domain K⟩⟫_ℂ =
      -((R.toFunPi K (R.psiVec K 0) 1).re : ℂ) := by
    rw [R.inner_piMeasure_eq_tsum K]
    rw [tsum_eq_single (1 : ℕ+)]
    · rw [R.toFunPi_opLK_constOnePi K 1]
      simp only [↓reduceIte, mul_neg]
      have h1 : (R.piWeight K 1 : ℂ) * (R.muRate K 1 : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_comm, R.muRate_one_mul_piWeight_one K, Complex.ofReal_one]
      have hconj : starRingEnd ℂ (R.toFunPi K (R.psiVec K 0) 1) =
          R.toFunPi K (R.psiVec K 0) 1 :=
        Complex.conj_eq_iff_im.mpr (R.toFunPi_psiVec_im_eq_zero K 0 1)
      have hre1 : ((R.toFunPi K (R.psiVec K 0) 1).re : ℂ) = R.toFunPi K (R.psiVec K 0) 1 :=
        Complex.ext rfl (R.toFunPi_psiVec_im_eq_zero K 0 1).symm
      rw [hconj, ← hre1]
      linear_combination -((R.toFunPi K (R.psiVec K 0) 1).re : ℂ) * h1
    · intro n hn
      simp [R.toFunPi_opLK_constOnePi K n, hn]
  rw [hR] at hsym
  have hre := congrArg Complex.re hsym
  rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.neg_re, Complex.ofReal_re] at hre
  linarith

/-- Telescoping flux identity for $\psi_0^{(K)}$:
$\lambda_n^{(K)} \pi_n^{(K)} (\psi_0^{(K)}(n+1) - \psi_0^{(K)}(n)) = \rho_0^{(K)} \sum_{k > n}
\pi_k^{(K)} \psi_0^{(K)}(k)$. -/
private lemma flux_psiVec_zero_eq_tsum_tail (K : ℕ+) (n : ℕ+) :
    R.lambdaRate K n * R.piWeight K n *
        ((R.toFunPi K (R.psiVec K 0) (n + 1)).re - (R.toFunPi K (R.psiVec K 0) n).re) =
      R.rhoSeq K 0 * ∑' k : ℕ+, if n < k then
        R.piWeight K k * (R.toFunPi K (R.psiVec K 0) k).re else 0 := by
  let ψ : ℕ+ → ℝ := fun k ↦ (R.toFunPi K (R.psiVec K 0) k).re
  let Δ : ℕ+ → ℝ := fun k ↦ R.lambdaRate K k * R.piWeight K k * (ψ (k + 1) - ψ k)
  have hLKB : ∀ k : ℕ+,
      R.lambdaRate K k * (ψ (k + 1) - ψ k) +
        R.muRate K k * ((if 1 < k then ψ (k - 1) else 0) - ψ k) =
      -R.rhoSeq K 0 * ψ k := fun k ↦ by
    have h1 := congrArg (fun u : Lp ℂ 2 (R.piMeasure K) ↦ (R.toFunPi K u k).re)
      (R.opLK_psiVec K 0)
    rw [R.toFunPi_opLK, R.toFunPi_smul, R.formalLKB_def] at h1
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at h1
    rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, ← neg_mul] at h1
    dsimp only [ψ]
    split_ifs at h1 ⊢ <;> simpa only [Complex.zero_re] using h1
  have hΔ1 : Δ 1 = ψ 1 - R.rhoSeq K 0 * (R.piWeight K 1 * ψ 1) := by
    have h := congrArg (fun x ↦ R.piWeight K 1 * x) (hLKB 1)
    simp only [lt_irrefl, ↓reduceIte, zero_sub, mul_neg] at h
    have hmp := R.muRate_one_mul_piWeight_one K
    dsimp only [Δ]
    linear_combination h + ψ 1 * hmp
  have hΔsucc : ∀ k : ℕ+,
      Δ (k + 1) = Δ k - R.rhoSeq K 0 * (R.piWeight K (k + 1) * ψ (k + 1)) := fun k ↦ by
    have h1lt : 1 < k + 1 := by change 1 < (k : ℕ) + 1; exact Nat.lt_succ_of_le k.pos
    have h := congrArg (fun x ↦ R.piWeight K (k + 1) * x) (hLKB (k + 1))
    simp only [h1lt, ↓reduceIte, pnat_add_one_sub_oneG] at h
    have hbal := R.lambdaRate_mul_piWeight K k
    dsimp only [Δ]
    linear_combination h + (ψ k - ψ (k + 1)) * hbal
  have hΔ_range : ∀ m : ℕ,
      Δ (pnatOfNatG m) =
        ψ 1 - R.rhoSeq K 0 * ∑ j ∈ Finset.range (m + 1),
          R.piWeight K (pnatOfNatG j) * ψ (pnatOfNatG j) := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, pnatOfNatG_zero]
      exact hΔ1
    | succ m ih =>
      rw [pnatOfNatG_succ, hΔsucc, ih, Finset.sum_range_succ (n := m + 1), pnatOfNatG_succ]
      ring
  have hsum_all : Summable (fun k : ℕ+ ↦ R.piWeight K k * ψ k) :=
    R.summable_piWeight_mul_psiVec_zero K
  have htsum_all : ∑' k : ℕ+, R.piWeight K k * ψ k =
      (⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re := by
    rw [R.inner_piMeasure_eq_tsum K]
    have hsum_c := R.summable_piWeight_mul_conj_mul K (R.psiVec K 0) (R.constOnePi K)
    rw [Complex.re_tsum hsum_c]
    refine tsum_congr fun k ↦ ?_
    simp [ψ]
  let m : ℕ := (n : ℕ) - 1
  have hm_pn : pnatOfNatG m = n := PNat.eq (Nat.sub_add_cancel n.pos)
  have hψ1 : ψ 1 = R.rhoSeq K 0 * ∑' k : ℕ+, R.piWeight K k * ψ k := by
    rw [htsum_all]; exact R.psiVec_zero_one_eq_rho_mul_inner K
  have hsplit : (∑' k : ℕ+, R.piWeight K k * ψ k) =
      (∑ j ∈ Finset.range (m + 1), R.piWeight K (pnatOfNatG j) * ψ (pnatOfNatG j)) +
        ∑' k : ℕ+, if n < k then R.piWeight K k * ψ k else 0 := by
    have hind_eq : (fun k : ℕ+ ↦ if n < k then R.piWeight K k * ψ k else 0) =
        {k : ℕ+ | n < k}.indicator (fun k ↦ R.piWeight K k * ψ k) :=
      funext fun k ↦ by simp [Set.indicator]
    rw [tsum_pnat_eq_tsum_natG,
      ← (summable_pnat_iff_natG.mp hsum_all).sum_add_tsum_nat_add (m + 1), hind_eq]
    congr 1
    rw [tsum_pnat_eq_tsum_natG, ← (summable_pnat_iff_natG.mp
      (hsum_all.indicator {k : ℕ+ | n < k})).sum_add_tsum_nat_add (m + 1)]
    have hzero : ∑ i ∈ Finset.range (m + 1),
        {k : ℕ+ | n < k}.indicator (fun k ↦ R.piWeight K k * ψ k) (pnatOfNatG i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hpos := n.pos
      have hle : ¬ n < pnatOfNatG i := by
        change ¬ (n : ℕ) < i + 1; dsimp only [m] at hi; omega
      simp [Set.indicator, hle]
    rw [hzero, zero_add]
    refine tsum_congr fun i ↦ ?_
    have hpos := n.pos
    have hgt : n < pnatOfNatG (i + (m + 1)) := by
      change (n : ℕ) < (i + (m + 1)) + 1; dsimp only [m]; omega
    simp [Set.indicator, hgt]
  have hΔn : Δ n = ψ 1 - R.rhoSeq K 0 * ∑ j ∈ Finset.range (m + 1),
      R.piWeight K (pnatOfNatG j) * ψ (pnatOfNatG j) := hm_pn ▸ hΔ_range m
  change Δ n = R.rhoSeq K 0 * ∑' k : ℕ+, if n < k then R.piWeight K k * ψ k else 0
  rw [hΔn, hψ1, hsplit]
  ring

/-- The ground-state eigenfunction $\psi_0^{(K)}$ of $L_K$ is strictly increasing on
$\mathbb{Z}_{>0}$. -/
theorem psiVec_zero_strictMono (K : ℕ+) :
    StrictMono (fun n : ℕ+ ↦ (R.toFunPi K (R.psiVec K 0) n).re) := by
  have hnat : StrictMono (fun k : ℕ ↦ (R.toFunPi K (R.psiVec K 0) (pnatOfNatG k)).re) := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    let n : ℕ+ := pnatOfNatG k
    have hflux := R.flux_psiVec_zero_eq_tsum_tail K n
    have hind_eq : (fun j : ℕ+ ↦ if n < j then
        R.piWeight K j * (R.toFunPi K (R.psiVec K 0) j).re else 0) =
        {j : ℕ+ | n < j}.indicator (fun j ↦
          R.piWeight K j * (R.toFunPi K (R.psiVec K 0) j).re) :=
      funext fun j ↦ by simp [Set.indicator]
    have hsum_tail : Summable (fun j : ℕ+ ↦ if n < j then
        R.piWeight K j * (R.toFunPi K (R.psiVec K 0) j).re else 0) := by
      rw [hind_eq]
      exact (R.summable_piWeight_mul_psiVec_zero K).indicator {j : ℕ+ | n < j}
    have htail_pos : 0 < ∑' j : ℕ+, if n < j then
        R.piWeight K j * (R.toFunPi K (R.psiVec K 0) j).re else 0 := by
      have hlt : n < n + 1 := Subtype.coe_lt_coe.mp (Nat.lt_succ_of_le le_rfl)
      have h1 : 0 < if n < n + 1 then
          R.piWeight K (n + 1) * (R.toFunPi K (R.psiVec K 0) (n + 1)).re else 0 := by
        simp [hlt, mul_pos (R.piWeight_pos K (n + 1)) (R.psiVec_zero_re_pos K (n + 1))]
      exact lt_of_lt_of_le h1 (hsum_tail.le_tsum (n + 1) fun j _ ↦ by
        split_ifs
        · exact mul_nonneg (R.piWeight_pos K j).le (R.psiVec_zero_re_pos K j).le
        · exact le_rfl)
    have hprod_pos : 0 < R.lambdaRate K n * R.piWeight K n *
        ((R.toFunPi K (R.psiVec K 0) (n + 1)).re - (R.toFunPi K (R.psiVec K 0) n).re) := by
      rw [hflux]; exact mul_pos (R.rhoSeq_pos K 0) htail_pos
    have hc_pos : 0 < R.lambdaRate K n * R.piWeight K n :=
      mul_pos (R.lambdaRate_pos K n) (R.piWeight_pos K n)
    have hdiff_pos : 0 < (R.toFunPi K (R.psiVec K 0) (n + 1)).re -
        (R.toFunPi K (R.psiVec K 0) n).re := by nlinarith
    rw [pnatOfNatG_succ]; linarith
  intro a b hab
  have ha : pnatOfNatG ((a : ℕ) - 1) = a := PNat.eq (Nat.sub_add_cancel a.pos)
  have hb : pnatOfNatG ((b : ℕ) - 1) = b := PNat.eq (Nat.sub_add_cancel b.pos)
  rw [← ha, ← hb]
  exact hnat (Nat.sub_lt_sub_right a.pos hab)

/-- **Uniform two-sided bounds on $\psi_0^{(K)}$** (Section 1.3, line 306): for each
$K \in \mathbb{Z}_{>0}$ there exists $D > 1$ such that
$D^{-1} \le \psi_0^{(K)}(n) \le D$ for all $n \in \mathbb{Z}_{>0}$. -/
theorem exists_psiVec_zero_bounds (K : ℕ+) :
    ∃ D > 1, ∀ n : ℕ+,
      D⁻¹ ≤ (R.toFunPi K (R.psiVec K 0) n).re ∧ (R.toFunPi K (R.psiVec K 0) n).re ≤ D := by
  let φ : ℕ+ → ℝ := fun n ↦ (R.phiVec K 0 n).re
  let ψ : ℕ+ → ℝ := fun n ↦ (R.toFunPi K (R.psiVec K 0) n).re
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  -- Step 1: `φ` is eventually strictly decreasing
  obtain ⟨xTilde, _, hV_lin⟩ := R.exists_potentialV_ge_linear
  let cV : ℝ := derivWithin R.d (Set.Ici 0) 0 / 2
  have hcV_pos : 0 < cV := half_pos R.derivWithin_d_zero_pos
  let N₀ : ℕ := max 3 (max (Nat.ceil (xTilde * K)) (Nat.ceil (R.rhoSeq K 0 / cV) + 1))
  have hV_gt : ∀ n : ℕ+, N₀ ≤ (n : ℕ) → R.rhoSeq K 0 < R.potentialV K n := fun n hn ↦ by
    have hx : xTilde * (K : ℝ) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn))
    have hlin : cV * (n : ℝ) ≤ R.potentialV K n := (hV_lin K n hx).2
    have hgt : R.rhoSeq K 0 / cV < (n : ℝ) := by
      have h1 : (Nat.ceil (R.rhoSeq K 0 / cV) + 1 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
      linarith [Nat.le_ceil (R.rhoSeq K 0 / cV)]
    have hmul : R.rhoSeq K 0 < cV * (n : ℝ) := by
      have := (div_lt_iff₀ hcV_pos).mp hgt; linarith
    linarith
  have hφ_anti : ∀ n : ℕ+, N₀ ≤ (n : ℕ) → φ (n + 1) < φ n := by
    intro n hn
    by_contra hle; push Not at hle
    let α : ℕ → ℝ := fun k ↦
      Real.sqrt (R.lambdaRate K (pnatOfNatG k) * R.muRate K (pnatOfNatG k + 1))
    let β : ℕ → ℝ := fun k ↦
      R.lambdaRate K (pnatOfNatG k) + R.muRate K (pnatOfNatG k) - R.rhoSeq K 0
    let u : ℕ → ℝ := fun k ↦ φ (pnatOfNatG k)
    let k₁ : ℕ := (n : ℕ) - 1
    have hk₁_pn : pnatOfNatG k₁ = n := PNat.eq (Nat.sub_add_cancel n.pos)
    have hn3 : 3 ≤ (n : ℕ) := le_trans (le_max_left _ _) hn
    have hrec : ∀ k : ℕ, k₁ ≤ k →
        α k * u (k + 1) + α (k - 1) * u (k - 1) - β k * u k = 0 := fun k hk ↦ by
      have h1lt : 1 < pnatOfNatG k := by
        change 1 < k + 1; dsimp only [k₁] at hk; omega
      have hpt := congrArg (fun w : l2Seq ↦ (w (pnatOfNatG k)).re) (R.calLK_phiVec K 0)
      rw [R.calLK_apply, R.formalLK_of_one_lt K _ h1lt] at hpt
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.sub_re, Complex.add_re,
        Complex.re_ofReal_mul] at hpt
      rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul] at hpt
      have hsub_pn : pnatOfNatG k - 1 = pnatOfNatG (k - 1) := by
        apply PNat.eq; rw [pnat_sub_one_valG h1lt]; change (k + 1) - 1 = (k - 1) + 1; omega
      have hk1_eq : pnatOfNatG (k - 1) + 1 = pnatOfNatG k := by
        rw [← pnatOfNatG_succ]; congr 1; dsimp only [k₁] at hk; omega
      rw [hsub_pn, ← pnatOfNatG_succ] at hpt
      dsimp only [α, β, u, φ]; rw [hk1_eq, ← pnatOfNatG_succ]; linarith
    have hdom : ∀ k : ℕ, k₁ ≤ k → α k + α (k - 1) < β k := fun k hk ↦ by
      have h1lt : 1 < pnatOfNatG k := by
        change 1 < k + 1; dsimp only [k₁] at hk; omega
      have hsub_pn : pnatOfNatG k - 1 = pnatOfNatG (k - 1) := by
        apply PNat.eq; rw [pnat_sub_one_valG h1lt]; change (k + 1) - 1 = (k - 1) + 1; omega
      have hk1_eq : pnatOfNatG (k - 1) + 1 = pnatOfNatG k := by
        rw [← pnatOfNatG_succ]; congr 1; dsimp only [k₁] at hk; omega
      have hV := hV_gt (pnatOfNatG k) (by
        change N₀ ≤ k + 1; dsimp only [k₁] at hk; omega)
      rw [R.potentialV_of_one_lt K h1lt, hsub_pn] at hV
      dsimp only [α, β]
      rw [hk1_eq]
      linarith
    have hmono_all : ∀ k : ℕ, k₁ + 1 ≤ k → u (k₁ + 1) ≤ u k := fun k hk ↦ by
      obtain ⟨d, rfl⟩ : ∃ d, k = (k₁ + 1) + d := ⟨k - (k₁ + 1), by omega⟩
      induction d with
      | zero => simp
      | succ d ih =>
        have hk1_gt1 : 1 < k₁ := by dsimp only [k₁]; omega
        have hstep := strictMonoOn_of_recurrence_nonneg (n₁ := k₁) (n₂ := (k₁ + 1) + d)
          hk1_gt1
          (fun m _ _ ↦ Real.sqrt_pos.mpr (mul_pos (R.lambdaRate_pos K _) (R.muRate_pos K _)))
          (fun m hm1 _ ↦ hdom m hm1)
          (fun m hm1 _ ↦ (hrec m hm1).ge)
          (by dsimp only [u]; rw [pnatOfNatG_succ, hk₁_pn]; exact R.phiVec_zero_re_pos K (n + 1))
          (by dsimp only [u]; rw [pnatOfNatG_succ, hk₁_pn]; exact hle)
          ((k₁ + 1) + d) (by omega) le_rfl
        exact (ih (by omega)).trans hstep.2.le
    have htend0 : Tendsto (fun d : ℕ ↦ φ (pnatOfNatG ((k₁ + 1) + d))) atTop (𝓝 0) := by
      have hsum : Summable (fun k : ℕ ↦ φ (pnatOfNatG k) ^ 2) := by
        have h := summable_pnat_iff_natG.mp
          (memℓp_two_iff_summable_norm_sqG.mp (lp.memℓp (R.phiVec K 0)))
        refine h.congr fun k ↦ ?_
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, R.phiVec_im_eq_zero K 0]
        simp [φ, sq]
      have hcof : Tendsto (fun k : ℕ ↦ φ (pnatOfNatG k) ^ 2) atTop (𝓝 0) := by
        simpa only [Nat.cofinite_eq_atTop] using hsum.tendsto_cofinite_zero
      have hsq0 : Tendsto (fun d : ℕ ↦ φ (pnatOfNatG ((k₁ + 1) + d)) ^ 2) atTop (𝓝 0) :=
        (hcof.comp (tendsto_add_atTop_nat (k₁ + 1))).congr fun d ↦ by
          simp [Nat.add_comm d (k₁ + 1)]
      refine squeeze_zero (fun _ ↦ (R.phiVec_zero_re_pos K _).le) (fun d ↦ ?_)
        (by simpa using (Real.continuous_sqrt.tendsto 0).comp hsq0)
      dsimp only [Function.comp_apply, φ]
      rw [Real.sqrt_sq (R.phiVec_zero_re_pos K _).le]
    have hpos_base : 0 < u (k₁ + 1) := by
      dsimp only [u]; rw [pnatOfNatG_succ, hk₁_pn]; exact R.phiVec_zero_re_pos K (n + 1)
    have hle0 : u (k₁ + 1) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend0 (Eventually.of_forall fun d ↦
        hmono_all ((k₁ + 1) + d) (by omega))
    linarith
  -- Step 2: `π_{k+1} ≤ (1/4) π_k` for `k ≥ N₁`
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp R.tendsto_b_div_d) (1 / 4) (by norm_num)
  let N₁ : ℕ := max N₀ (Nat.ceil (max M₁ 0 * K) + 1)
  have hpi_quarter : ∀ k : ℕ+, N₁ ≤ (k : ℕ) →
      R.piWeight K (k + 1) ≤ (1 / 4 : ℝ) * R.piWeight K k := by
    intro k hk
    have hk_ge : Nat.ceil (max M₁ 0 * K) ≤ (k : ℕ) := by
      have h1 := le_trans (le_max_right _ _) hk; omega
    have hk_real : max M₁ 0 ≤ (k : ℝ) / K :=
      (le_div_iff₀ hKpos).mpr ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk_ge))
    have hk1_le : (k : ℝ) ≤ ((k + 1 : ℕ+) : ℝ) := by
      simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]; linarith
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ+) : ℝ) / K := div_pos (Nat.cast_pos.mpr (k + 1).pos) hKpos
    have hm := hM₁ (((k + 1 : ℕ+) : ℝ) / K)
      (le_trans (le_max_left M₁ 0) (hk_real.trans (div_le_div_of_nonneg_right hk1_le hKpos.le)))
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_pos (R.b_pos hk1_pos) (R.d_pos hk1_pos)).le] at hm
    have hrat : R.lambdaRate K k / R.muRate K (k + 1) ≤ 1 / 4 := by
      rw [R.lambdaRate_def, R.muRate_def, mul_div_mul_left _ _ hKpos.ne']
      have hble := R.b_mono (div_nonneg (Nat.cast_nonneg _) hKpos.le) hk1_pos.le
        (div_le_div_of_nonneg_right hk1_le hKpos.le)
      exact (div_le_div_of_nonneg_right hble (R.d_pos hk1_pos).le).trans hm.le
    rw [R.piWeight_succ K k, mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right hrat (R.piWeight_pos K k).le
  have hpi_psi_rel : ∀ k : ℕ+, R.piWeight K k * ψ k = Real.sqrt (R.piWeight K k) * φ k := fun k ↦ by
    dsimp only [ψ, φ]
    rw [R.toFunPi_psiVec, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    have hsq : R.piWeight K k * (Real.sqrt (R.piWeight K k))⁻¹ = Real.sqrt (R.piWeight K k) := by
      calc R.piWeight K k * (Real.sqrt (R.piWeight K k))⁻¹
          = (Real.sqrt (R.piWeight K k) * Real.sqrt (R.piWeight K k)) *
              (Real.sqrt (R.piWeight K k))⁻¹ := by
            rw [Real.mul_self_sqrt (R.piWeight_pos K k).le]
        _ = Real.sqrt (R.piWeight K k) :=
            mul_inv_cancel_right₀ (Real.sqrt_pos.mpr (R.piWeight_pos K k)).ne' _
    linear_combination φ k * hsq
  have hpi_psi_half : ∀ k : ℕ+, N₁ ≤ (k : ℕ) →
      R.piWeight K (k + 1) * ψ (k + 1) ≤ (1 / 2 : ℝ) * (R.piWeight K k * ψ k) := fun k hk ↦ by
    rw [hpi_psi_rel (k + 1), hpi_psi_rel k]
    have hsqrt : Real.sqrt (R.piWeight K (k + 1)) ≤ (1 / 2 : ℝ) * Real.sqrt (R.piWeight K k) := by
      calc Real.sqrt (R.piWeight K (k + 1))
          ≤ Real.sqrt ((1 / 4 : ℝ) * R.piWeight K k) := Real.sqrt_le_sqrt (hpi_quarter k hk)
        _ = (1 / 2 : ℝ) * Real.sqrt (R.piWeight K k) := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
                rw [one_div, Real.sqrt_inv, show (4 : ℝ) = 2 ^ 2 by norm_num,
                  Real.sqrt_sq (by norm_num)]
                norm_num]
    calc Real.sqrt (R.piWeight K (k + 1)) * φ (k + 1)
        ≤ ((1 / 2 : ℝ) * Real.sqrt (R.piWeight K k)) * φ k :=
          mul_le_mul hsqrt (hφ_anti k (le_trans (le_max_left _ _) hk)).le
            (R.phiVec_zero_re_pos K (k + 1)).le (by positivity)
      _ = (1 / 2 : ℝ) * (Real.sqrt (R.piWeight K k) * φ k) := by ring
  -- Step 3: Geometric tail bound `∑_{k > n} π_k ψ_k ≤ 2 π_{n+1} ψ_{n+1}` for `n ≥ N₁`
  have htail_le : ∀ n : ℕ+, N₁ ≤ (n : ℕ) →
      (∑' k : ℕ+, if n < k then R.piWeight K k * ψ k else 0) ≤
        2 * (R.piWeight K (n + 1) * ψ (n + 1)) := by
    intro n hn
    have hsum_all : Summable (fun k : ℕ+ ↦ R.piWeight K k * ψ k) :=
      R.summable_piWeight_mul_psiVec_zero K
    let m : ℕ := (n : ℕ) - 1
    have hsplit : (∑' k : ℕ+, if n < k then R.piWeight K k * ψ k else 0) =
        ∑' i : ℕ, R.piWeight K (pnatOfNatG (i + (m + 1))) * ψ (pnatOfNatG (i + (m + 1))) := by
      have hind_eq : (fun k : ℕ+ ↦ if n < k then R.piWeight K k * ψ k else 0) =
          {k : ℕ+ | n < k}.indicator (fun k ↦ R.piWeight K k * ψ k) :=
        funext fun k ↦ by simp [Set.indicator]
      rw [hind_eq, tsum_pnat_eq_tsum_natG, ← (summable_pnat_iff_natG.mp
        (hsum_all.indicator {k : ℕ+ | n < k})).sum_add_tsum_nat_add (m + 1)]
      have hzero : ∑ i ∈ Finset.range (m + 1),
          {k : ℕ+ | n < k}.indicator (fun k ↦ R.piWeight K k * ψ k) (pnatOfNatG i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        have hle : ¬ n < pnatOfNatG i := by
          change ¬ (n : ℕ) < i + 1; dsimp only [m] at hi; omega
        simp [Set.indicator, hle]
      rw [hzero, zero_add]
      refine tsum_congr fun i ↦ ?_
      have hgt : n < pnatOfNatG (i + (m + 1)) := by
        change (n : ℕ) < (i + (m + 1)) + 1; dsimp only [m]; omega
      simp [Set.indicator, hgt]
    rw [hsplit]
    have hstep : ∀ i : ℕ,
        R.piWeight K (pnatOfNatG (i + (m + 1))) * ψ (pnatOfNatG (i + (m + 1))) ≤
          (R.piWeight K (n + 1) * ψ (n + 1)) * (1 / 2 : ℝ) ^ i := by
      intro i
      induction i with
      | zero =>
        have hp : pnatOfNatG (0 + (m + 1)) = n + 1 :=
          PNat.eq (by change 0 + ((n : ℕ) - 1 + 1) + 1 = (n : ℕ) + 1; omega)
        rw [hp]
        simp
      | succ i ih =>
        let j : ℕ+ := pnatOfNatG (i + (m + 1))
        have hp : pnatOfNatG ((i + 1) + (m + 1)) = j + 1 :=
          PNat.eq (by change ((i + 1) + (m + 1)) + 1 = (i + (m + 1) + 1) + 1; omega)
        rw [hp]
        have hj_ge : N₁ ≤ (j : ℕ) := by change N₁ ≤ i + ((n : ℕ) - 1 + 1) + 1; omega
        calc R.piWeight K (j + 1) * ψ (j + 1)
            ≤ (1 / 2 : ℝ) * (R.piWeight K j * ψ j) := hpi_psi_half j hj_ge
          _ ≤ (1 / 2 : ℝ) * ((R.piWeight K (n + 1) * ψ (n + 1)) * (1 / 2 : ℝ) ^ i) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (R.piWeight K (n + 1) * ψ (n + 1)) * (1 / 2 : ℝ) ^ (i + 1) := by
              rw [pow_succ]; ring
    have hs_shift : Summable (fun i : ℕ ↦
        R.piWeight K (pnatOfNatG (i + (m + 1))) * ψ (pnatOfNatG (i + (m + 1)))) :=
      (summable_nat_add_iff (m + 1)).mpr (summable_pnat_iff_natG.mp hsum_all)
    calc ∑' i : ℕ, R.piWeight K (pnatOfNatG (i + (m + 1))) * ψ (pnatOfNatG (i + (m + 1)))
        ≤ ∑' i : ℕ, (R.piWeight K (n + 1) * ψ (n + 1)) * (1 / 2 : ℝ) ^ i :=
          hs_shift.tsum_le_tsum hstep
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      _ = 2 * (R.piWeight K (n + 1) * ψ (n + 1)) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  -- Step 4: Difference bound `ψ(n+1) - ψ(n) ≤ (2 ρ_0 / μ_{n+1}) ψ(n+1)` for `n ≥ N₁`
  have hdiff_le : ∀ n : ℕ+, N₁ ≤ (n : ℕ) →
      ψ (n + 1) - ψ n ≤ (2 * R.rhoSeq K 0 / R.muRate K (n + 1)) * ψ (n + 1) := by
    intro n hn
    have hflux := R.flux_psiVec_zero_eq_tsum_tail K n
    rw [R.lambdaRate_mul_piWeight K n] at hflux
    have htail := htail_le n hn
    have hmul : R.muRate K (n + 1) * R.piWeight K (n + 1) * (ψ (n + 1) - ψ n) ≤
        R.rhoSeq K 0 * (2 * (R.piWeight K (n + 1) * ψ (n + 1))) :=
      hflux.le.trans (mul_le_mul_of_nonneg_left htail (R.rhoSeq_pos K 0).le)
    have hpi_pos : 0 < R.piWeight K (n + 1) := R.piWeight_pos K (n + 1)
    have hmu_pos : 0 < R.muRate K (n + 1) := R.muRate_pos K (n + 1)
    have h1 : R.muRate K (n + 1) * (ψ (n + 1) - ψ n) ≤ 2 * R.rhoSeq K 0 * ψ (n + 1) :=
      le_of_mul_le_mul_right (by linarith) hpi_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hmu_pos]
    linarith
  -- Step 5: `Summable (fun n ↦ (R.muRate K (n + 1))⁻¹)`
  have hsum_inv_mu : Summable (fun n : ℕ+ ↦ (R.muRate K (n + 1))⁻¹) := by
    refine (R.summable_inv_lambda_mul_piWeight_mul_tsum_tail K).of_nonneg_of_le
      (fun n ↦ inv_nonneg.mpr (R.muRate_pos K (n + 1)).le) (fun n ↦ ?_)
    have hid : (R.muRate K (n + 1))⁻¹ =
        (R.lambdaRate K n * R.piWeight K n)⁻¹ * R.piWeight K (n + 1) := by
      rw [R.lambdaRate_mul_piWeight K n]
      field_simp [(R.muRate_pos K (n + 1)).ne', (R.piWeight_pos K (n + 1)).ne']
    rw [hid]
    refine mul_le_mul_of_nonneg_left ?_
      (inv_nonneg.mpr (mul_pos (R.lambdaRate_pos K n) (R.piWeight_pos K n)).le)
    have hs : Summable (fun k : ℕ ↦ R.piWeight K (n + ⟨k + 1, Nat.succ_pos k⟩)) := by
      have h := summable_pnat_iff_natG.mp (R.summable_piWeight K)
      rw [← summable_nat_add_iff (n : ℕ)] at h
      exact h.congr fun k ↦ by
        congr 1; exact Subtype.ext (by change k + (n : ℕ) + 1 = (n : ℕ) + (k + 1); omega)
    have h0 : n + ⟨0 + 1, Nat.succ_pos 0⟩ = n + 1 := rfl
    exact h0 ▸ hs.le_tsum 0 fun k _ ↦ (R.piWeight_pos K _).le
  -- Step 6: Uniform exponential upper bound on `ψ(n)`
  have htend_inv_mu : Tendsto (fun k : ℕ ↦ (R.muRate K (pnatOfNatG k + 1))⁻¹) atTop (𝓝 0) := by
    have h := (summable_pnat_iff_natG.mp hsum_inv_mu).tendsto_cofinite_zero
    rwa [Nat.cofinite_eq_atTop] at h
  obtain ⟨N₂_raw, hN₂⟩ := (Metric.tendsto_atTop.mp htend_inv_mu)
    (1 / (4 * R.rhoSeq K 0)) (div_pos one_pos (mul_pos (by norm_num) (R.rhoSeq_pos K 0)))
  let N₂ : ℕ := max N₁ (N₂_raw + 1)
  have hstep_exp : ∀ n : ℕ+, N₂ ≤ (n : ℕ) →
      ψ (n + 1) ≤ Real.exp (4 * R.rhoSeq K 0 * (R.muRate K (n + 1))⁻¹) * ψ n := by
    intro n hn
    let x : ℝ := 2 * R.rhoSeq K 0 / R.muRate K (n + 1)
    have hx_nn : 0 ≤ x := div_nonneg (mul_nonneg (by norm_num) (R.rhoSeq_pos K 0).le)
      (R.muRate_pos K (n + 1)).le
    have hx_half : x ≤ 1 / 2 := by
      have hm := hN₂ ((n : ℕ) - 1) (by
        have : N₂_raw + 1 ≤ (n : ℕ) := le_trans (le_max_right _ _) hn; omega)
      have hpn : pnatOfNatG ((n : ℕ) - 1) = n := PNat.eq (Nat.sub_add_cancel n.pos)
      rw [hpn, Real.dist_eq, sub_zero,
        abs_of_nonneg (inv_nonneg.mpr (R.muRate_pos K (n + 1)).le)] at hm
      dsimp only [x]
      rw [div_eq_mul_inv]
      have hlt : 2 * R.rhoSeq K 0 * (R.muRate K (n + 1))⁻¹ <
          2 * R.rhoSeq K 0 * (1 / (4 * R.rhoSeq K 0)) :=
        mul_lt_mul_of_pos_left hm (mul_pos two_pos (R.rhoSeq_pos K 0))
      have heq : 2 * R.rhoSeq K 0 * (1 / (4 * R.rhoSeq K 0)) = 1 / 2 := by
        field_simp [(R.rhoSeq_pos K 0).ne']; ring
      linarith
    have h1x : (1 - x) * ψ (n + 1) ≤ ψ n := by
      have hd := hdiff_le n (le_trans (le_max_left _ _) hn); dsimp only [x]; linarith
    have hinv_le : (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
      have hpos1 : 0 < 1 - x := by linarith
      have hmul_le : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
      calc (1 - x)⁻¹ = (1 - x)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (1 - x)⁻¹ * ((1 + 2 * x) * (1 - x)) :=
            mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hpos1.le)
        _ = 1 + 2 * x := by
            rw [mul_comm (1 + 2 * x), ← mul_assoc, inv_mul_cancel₀ hpos1.ne', one_mul]
        _ ≤ Real.exp (2 * x) := (Real.add_one_le_exp (2 * x)).trans_eq' (add_comm _ _)
    calc ψ (n + 1) = (1 - x)⁻¹ * ((1 - x) * ψ (n + 1)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (by linarith : 1 - x ≠ 0), one_mul]
      _ ≤ Real.exp (2 * x) * ψ n :=
          mul_le_mul hinv_le h1x (mul_nonneg (by linarith) (R.psiVec_zero_re_pos K (n + 1)).le)
            (Real.exp_pos _).le
      _ = Real.exp (4 * R.rhoSeq K 0 * (R.muRate K (n + 1))⁻¹) * ψ n := by
          congr 2; dsimp only [x]; ring
  let nBase : ℕ+ := pnatOfNatG N₂
  let M : ℝ := ψ nBase * Real.exp (4 * R.rhoSeq K 0 * ∑' k : ℕ+, (R.muRate K (k + 1))⁻¹)
  have hψ_le_M : ∀ n : ℕ+, ψ n ≤ M := by
    intro n
    by_cases hle : (n : ℕ) ≤ (nBase : ℕ)
    · have hmono := (R.psiVec_zero_strictMono K).monotone (Subtype.coe_le_coe.mp hle)
      have hexp1 : 1 ≤ Real.exp (4 * R.rhoSeq K 0 * ∑' k : ℕ+, (R.muRate K (k + 1))⁻¹) :=
        Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) (R.rhoSeq_pos K 0).le)
          (tsum_nonneg fun k ↦ inv_nonneg.mpr (R.muRate_pos K (k + 1)).le))
      calc ψ n ≤ ψ nBase := hmono
        _ = ψ nBase * 1 := (mul_one _).symm
        _ ≤ M := mul_le_mul_of_nonneg_left hexp1 (R.psiVec_zero_re_pos K nBase).le
    · push Not at hle
      obtain ⟨d, hd⟩ : ∃ d, (n : ℕ) = (nBase : ℕ) + d := ⟨(n : ℕ) - (nBase : ℕ), by omega⟩
      have hind : ∀ j : ℕ,
          ψ (pnatOfNatG (N₂ + j)) ≤
            ψ nBase * Real.exp (4 * R.rhoSeq K 0 *
              ∑ i ∈ Finset.range j, (R.muRate K (pnatOfNatG (N₂ + i) + 1))⁻¹) := by
        intro j
        induction j with
        | zero => simp [nBase]
        | succ j ih =>
          have hp : pnatOfNatG (N₂ + (j + 1)) = pnatOfNatG (N₂ + j) + 1 :=
            PNat.eq (by change N₂ + (j + 1) + 1 = (N₂ + j + 1) + 1; omega)
          rw [hp, Finset.sum_range_succ, mul_add, Real.exp_add]
          calc ψ (pnatOfNatG (N₂ + j) + 1)
              ≤ Real.exp (4 * R.rhoSeq K 0 * (R.muRate K (pnatOfNatG (N₂ + j) + 1))⁻¹) *
                  ψ (pnatOfNatG (N₂ + j)) :=
                hstep_exp (pnatOfNatG (N₂ + j)) (by change N₂ ≤ N₂ + j + 1; omega)
            _ ≤ Real.exp (4 * R.rhoSeq K 0 * (R.muRate K (pnatOfNatG (N₂ + j) + 1))⁻¹) *
                  (ψ nBase * Real.exp (4 * R.rhoSeq K 0 *
                    ∑ i ∈ Finset.range j, (R.muRate K (pnatOfNatG (N₂ + i) + 1))⁻¹)) :=
                mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
            _ = ψ nBase * (Real.exp (4 * R.rhoSeq K 0 *
                    ∑ i ∈ Finset.range j, (R.muRate K (pnatOfNatG (N₂ + i) + 1))⁻¹) *
                  Real.exp (4 * R.rhoSeq K 0 * (R.muRate K (pnatOfNatG (N₂ + j) + 1))⁻¹)) := by
                ring
      have hpn_eq : pnatOfNatG (N₂ + d) = n :=
        PNat.eq (by change N₂ + d + 1 = (n : ℕ); have : (nBase : ℕ) = N₂ + 1 := rfl; omega)
      have hsum_le : (∑ i ∈ Finset.range d, (R.muRate K (pnatOfNatG (N₂ + i) + 1))⁻¹) ≤
          ∑' k : ℕ+, (R.muRate K (k + 1))⁻¹ := by
        rw [tsum_pnat_eq_tsum_natG]
        have hnat := summable_pnat_iff_natG.mp hsum_inv_mu
        calc ∑ i ∈ Finset.range d, (R.muRate K (pnatOfNatG (N₂ + i) + 1))⁻¹
            ≤ ∑' i : ℕ, (R.muRate K (pnatOfNatG (N₂ + i) + 1))⁻¹ :=
              ((summable_nat_add_iff N₂).mpr hnat |>.congr fun i ↦ by
                congr 2; rw [add_comm i N₂]).sum_le_tsum _ fun _ _ ↦
                inv_nonneg.mpr (R.muRate_pos K _).le
          _ ≤ ∑' k : ℕ, (R.muRate K (pnatOfNatG k + 1))⁻¹ := by
              rw [← hnat.sum_add_tsum_nat_add N₂]
              have heq : (∑' i : ℕ, (R.muRate K (pnatOfNatG (i + N₂) + 1))⁻¹) =
                  ∑' i : ℕ, (R.muRate K (pnatOfNatG (N₂ + i) + 1))⁻¹ :=
                tsum_congr fun i ↦ by congr 2; rw [add_comm i N₂]
              rw [heq]
              exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
                inv_nonneg.mpr (R.muRate_pos K _).le)
      calc ψ n = ψ (pnatOfNatG (N₂ + d)) := by rw [hpn_eq]
        _ ≤ ψ nBase * Real.exp (4 * R.rhoSeq K 0 *
              ∑ i ∈ Finset.range d, (R.muRate K (pnatOfNatG (N₂ + i) + 1))⁻¹) := hind d
        _ ≤ M := mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le
                (mul_nonneg (by norm_num) (R.rhoSeq_pos K 0).le)))
              (R.psiVec_zero_re_pos K nBase).le
  let D : ℝ := max (max M ((ψ 1)⁻¹)) 2
  refine ⟨D, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun n ↦ ⟨?_, ?_⟩⟩
  · have h1 : (ψ 1)⁻¹ ≤ D := (le_max_right M (ψ 1)⁻¹).trans (le_max_left _ 2)
    calc D⁻¹ ≤ ((ψ 1)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (R.psiVec_zero_re_pos K 1)) h1
      _ = ψ 1 := inv_inv _
      _ ≤ ψ n := (R.psiVec_zero_strictMono K).monotone n.pos
  · exact (hψ_le_M n).trans ((le_max_left M (ψ 1)⁻¹).trans (le_max_left _ 2))

/-! ### 2. Quasi-Stationary Distribution $\nu^{(K)}$ and Spectral Killed Semigroup $S_t^{(K)}$ -/

/-- Pointwise weights $\nu^{(K)}(\{n\}) = \frac{\pi_n^{(K)} \psi_0^{(K)}(n)}
{\langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}}}$ of the quasi-stationary distribution
(`\label{QSD}`, line 302). -/
def qsdWeight (K : ℕ+) (n : ℕ+) : ℝ :=
  R.piWeight K n * (R.toFunPi K (R.psiVec K 0) n).re /
    (⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re

lemma qsdWeight_def (K : ℕ+) (n : ℕ+) :
    R.qsdWeight K n =
      R.piWeight K n * (R.toFunPi K (R.psiVec K 0) n).re /
        (⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re := by rfl

lemma qsdWeight_pos (K : ℕ+) (n : ℕ+) : 0 < R.qsdWeight K n :=
  div_pos (mul_pos (R.piWeight_pos K n) (R.psiVec_zero_re_pos K n))
    (R.inner_psiVec_zero_constOnePi_pos K)

theorem summable_qsdWeight (K : ℕ+) : Summable (R.qsdWeight K) :=
  (R.summable_piWeight_mul_psiVec_zero K).div_const _

@[simp, grind =]
theorem tsum_qsdWeight (K : ℕ+) : ∑' n : ℕ+, R.qsdWeight K n = 1 := by
  simp_rw [R.qsdWeight_def, div_eq_mul_inv, tsum_mul_right]
  have htsum : ∑' n : ℕ+, R.piWeight K n * (R.toFunPi K (R.psiVec K 0) n).re =
      (⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re := by
    rw [R.inner_piMeasure_eq_tsum K]
    have hsum_c := R.summable_piWeight_mul_conj_mul K (R.psiVec K 0) (R.constOnePi K)
    rw [Complex.re_tsum hsum_c]
    exact tsum_congr fun n ↦ by simp
  rw [htsum]
  exact mul_inv_cancel₀ (R.inner_psiVec_zero_constOnePi_pos K).ne'

/-- The unique quasi-stationary probability distribution $\nu^{(K)}$ on $\mathbb{Z}_{>0}$
(`\label{QSD}`, line 302). -/
def qsdMeasure (K : ℕ+) : Measure ℕ+ :=
  Measure.sum fun n : ℕ+ ↦ ENNReal.ofReal (R.qsdWeight K n) • Measure.dirac n

lemma qsdMeasure_def (K : ℕ+) :
    R.qsdMeasure K =
      Measure.sum fun n : ℕ+ ↦ ENNReal.ofReal (R.qsdWeight K n) • Measure.dirac n := by
  rfl

instance isProbabilityMeasure_qsdMeasure (K : ℕ+) : IsProbabilityMeasure (R.qsdMeasure K) := by
  refine ⟨?_⟩
  rw [R.qsdMeasure_def K, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (R.qsdWeight_pos K n).le) (R.summable_qsdWeight K),
    R.tsum_qsdWeight K, ENNReal.ofReal_one]

/-- Spectral multiplier sequence $j \mapsto e^{-\max(t, 0)\rho_j^{(K)}} \in \ell^\infty(\mathbb{N};
\mathbb{C})$ defining the killed semigroup $S_t^{(K)}$. -/
private def killedMultiplier (K : ℕ+) (t : ℝ) : lp (fun _ : ℕ ↦ ℂ) ⊤ :=
  ⟨fun j : ℕ ↦ (Real.exp (-max t 0 * R.rhoSeq K j) : ℂ),
    memℓp_infty ⟨1, by
      rintro _ ⟨j, rfl⟩
      dsimp only
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right t 0))
        (R.rhoSeq_pos K j).le⟩⟩

/-- The killed birth-and-death semigroup $(S_t^{(K)})_{t \ge 0}$ acting on
$L^2(\pi^{(K)}; \mathbb{C})$, defined spectrally via $S_t^{(K)} \psi_j^{(K)} =
e^{-t \rho_j^{(K)}} \psi_j^{(K)}$ for $t \ge 0$ (and extended constantly for $t < 0$). -/
def killedSemigroupOp (K : ℕ+) (t : ℝ) :
    Lp ℂ 2 (R.piMeasure K) →L[ℂ] Lp ℂ 2 (R.piMeasure K) :=
  ((R.psiBasis K).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (lp.diagonalCLM (R.killedMultiplier K t))).comp
    (R.psiBasis K).repr.toContinuousLinearEquiv.toContinuousLinearMap

private lemma killedSemigroupOp_apply (K : ℕ+) (t : ℝ) (f : Lp ℂ 2 (R.piMeasure K)) :
    R.killedSemigroupOp K t f =
      (R.psiBasis K).repr.symm (lp.diagonalCLM (R.killedMultiplier K t) ((R.psiBasis K).repr f)) :=
  rfl

/-- Spectral coordinates of $S_t^{(K)} f$ in the eigenbasis $(\psi_j^{(K)})_{j \ge 0}$. -/
theorem repr_killedSemigroupOp (K : ℕ+) {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℂ 2 (R.piMeasure K)) (j : ℕ) :
    ((R.psiBasis K).repr (R.killedSemigroupOp K t f)) j =
      (Real.exp (-t * R.rhoSeq K j) : ℂ) * ((R.psiBasis K).repr f) j := by
  rw [R.killedSemigroupOp_apply, LinearIsometryEquiv.apply_symm_apply, lp.diagonalCLM_apply]
  simp only [killedMultiplier, max_eq_left ht]

@[simp, grind =]
theorem killedSemigroupOp_psiVec (K : ℕ+) {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    R.killedSemigroupOp K t (R.psiVec K j) =
      (Real.exp (-t * R.rhoSeq K j) : ℂ) • R.psiVec K j := by
  apply (R.psiBasis K).repr.injective; ext i
  rw [R.repr_killedSemigroupOp K ht, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    ← R.psiBasis_apply K j, HilbertBasis.repr_self, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

@[simp, grind =]
theorem killedSemigroupOp_zero (K : ℕ+) :
    R.killedSemigroupOp K 0 = ContinuousLinearMap.id ℂ (Lp ℂ 2 (R.piMeasure K)) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have h1 : R.killedMultiplier K 0 = 1 := by ext j; simp [killedMultiplier]
  rw [R.killedSemigroupOp_apply, h1, lp.diagonalCLM_one, ContinuousLinearMap.id_apply,
    LinearIsometryEquiv.symm_apply_apply, ContinuousLinearMap.id_apply]

theorem killedSemigroupOp_add (K : ℕ+) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    R.killedSemigroupOp K (s + t) =
      (R.killedSemigroupOp K s).comp (R.killedSemigroupOp K t) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hmul : R.killedMultiplier K (s + t) =
      R.killedMultiplier K s * R.killedMultiplier K t := by
    ext j
    change (Real.exp (-max (s + t) 0 * R.rhoSeq K j) : ℂ) =
      (Real.exp (-max s 0 * R.rhoSeq K j) : ℂ) * (Real.exp (-max t 0 * R.rhoSeq K j) : ℂ)
    rw [max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht),
      ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  rw [ContinuousLinearMap.comp_apply, R.killedSemigroupOp_apply, R.killedSemigroupOp_apply,
    R.killedSemigroupOp_apply, hmul, lp.diagonalCLM_mul, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem killedSemigroupOp_isSelfAdjoint (K : ℕ+) (t : ℝ) :
    IsSelfAdjoint (R.killedSemigroupOp K t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun f ↦ ?_
  apply ext_inner_left ℂ; intro g
  rw [ContinuousLinearMap.adjoint_inner_right, ← (R.psiBasis K).repr.inner_map_map,
    ← (R.psiBasis K).repr.inner_map_map g, R.killedSemigroupOp_apply, R.killedSemigroupOp_apply,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun j ↦ ?_
  simp only [lp.diagonalCLM_apply, killedMultiplier, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal]
  ring

theorem killedSemigroupOp_norm_le (K : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    ‖R.killedSemigroupOp K t‖ ≤ Real.exp (-t * R.rhoSeq K 0) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun f ↦ ?_
  rw [R.killedSemigroupOp_apply, (R.psiBasis K).repr.symm.norm_map]
  have hle : ‖R.killedMultiplier K t‖ ≤ Real.exp (-t * R.rhoSeq K 0) := by
    refine lp.norm_le_of_forall_le (Real.exp_pos _).le fun j ↦ ?_
    simp only [killedMultiplier, max_eq_left ht, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left ((R.rhoSeq_strictMono K).monotone (Nat.zero_le j))
      (neg_nonpos.mpr ht)
  calc ‖lp.diagonalCLM (R.killedMultiplier K t) ((R.psiBasis K).repr f)‖
      ≤ ‖lp.diagonalCLM (R.killedMultiplier K t)‖ * ‖(R.psiBasis K).repr f‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖R.killedMultiplier K t‖ * ‖f‖ := by
        rw [lp.norm_diagonalCLM, (R.psiBasis K).repr.norm_map]
    _ ≤ Real.exp (-t * R.rhoSeq K 0) * ‖f‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg f)

theorem tendsto_killedSemigroupOp_zero (K : ℕ+) (f : Lp ℂ 2 (R.piMeasure K)) :
    Tendsto (fun t : ℝ ↦ R.killedSemigroupOp K t f) (𝓝 0) (𝓝 f) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let x : lp (fun _ : ℕ ↦ ℂ) 2 := (R.psiBasis K).repr f
  have hsum : Summable (fun j : ℕ ↦ ‖x j‖ ^ 2) :=
    (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x).summable.congr (fun j ↦ by
      simp [ENNReal.toReal_ofNat])
  have hhas : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, ‖x j‖ ^ 2) atTop
      (𝓝 (∑' j : ℕ, ‖x j‖ ^ 2)) := hsum.hasSum.tendsto_sum_nat
  have htend_tail : Tendsto (fun n : ℕ ↦ ∑' j : ℕ, ‖x (j + n)‖ ^ 2) atTop (𝓝 0) := by
    have hsub : (fun n : ℕ ↦ ∑' j : ℕ, ‖x (j + n)‖ ^ 2) =
        fun n : ℕ ↦ (∑' j : ℕ, ‖x j‖ ^ 2) - ∑ j ∈ Finset.range n, ‖x j‖ ^ 2 := by
      ext n; exact eq_sub_of_add_eq' (hsum.sum_add_tsum_nat_add n)
    rw [hsub, ← sub_self (∑' j : ℕ, ‖x j‖ ^ 2)]
    exact Tendsto.sub tendsto_const_nhds hhas
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_tail) (ε ^ 2 / 2) (by positivity)
  have htail : ∑' j : ℕ, ‖x (j + N)‖ ^ 2 < ε ^ 2 / 2 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)] at h1; exact h1
  have hcont : Continuous (fun t : ℝ ↦
      ∑ j ∈ Finset.range N, (1 - Real.exp (-max t 0 * R.rhoSeq K j)) ^ 2 * ‖x j‖ ^ 2) := by
    continuity
  have hzero0 : (∑ j ∈ Finset.range N,
      (1 - Real.exp (-max (0 : ℝ) 0 * R.rhoSeq K j)) ^ 2 * ‖x j‖ ^ 2) = 0 := by simp
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hcont.continuousAt (ε ^ 2 / 2) (by positivity)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun {t} ht ↦ ?_⟩
  rw [dist_eq_norm]
  have hnorm_sq : ‖R.killedSemigroupOp K t f - f‖ ^ 2 =
      ∑' j : ℕ, (1 - Real.exp (-max t 0 * R.rhoSeq K j)) ^ 2 * ‖x j‖ ^ 2 := by
    have hdiff : R.killedSemigroupOp K t f - f =
        (R.psiBasis K).repr.symm (lp.diagonalCLM (R.killedMultiplier K t - 1) x) := by
      have hsub_op : lp.diagonalCLM (p := 2) (R.killedMultiplier K t - 1) =
          lp.diagonalCLM (R.killedMultiplier K t) - ContinuousLinearMap.id ℂ _ := by
        rw [sub_eq_add_neg, ← neg_one_smul ℂ (1 : lp (fun _ : ℕ ↦ ℂ) ⊤), lp.diagonalCLM_add,
          lp.diagonalCLM_smul, lp.diagonalCLM_one, neg_one_smul, ← sub_eq_add_neg]
      rw [hsub_op, sub_apply, ContinuousLinearMap.id_apply, map_sub,
        LinearIsometryEquiv.symm_apply_apply]; rfl
    rw [hdiff, LinearIsometryEquiv.norm_map]
    have h := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      (lp.diagonalCLM (R.killedMultiplier K t - 1) x)).tsum_eq
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [← h]
    refine tsum_congr fun j ↦ ?_
    rw [lp.diagonalCLM_apply]
    change ‖((Real.exp (-max t 0 * R.rhoSeq K j) : ℂ) - 1) * x j‖ ^ 2 = _
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hsum_term : Summable (fun j : ℕ ↦
      (1 - Real.exp (-max t 0 * R.rhoSeq K j)) ^ 2 * ‖x j‖ ^ 2) := by
    refine hsum.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun j ↦ ?_)
    have h0 : 0 < Real.exp (-max t 0 * R.rhoSeq K j) := Real.exp_pos _
    have h1 : Real.exp (-max t 0 * R.rhoSeq K j) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right t 0)) (R.rhoSeq_pos K j).le)
    have hsq : (1 - Real.exp (-max t 0 * R.rhoSeq K j)) ^ 2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hsq
  have hsplit : (∑' j : ℕ, (1 - Real.exp (-max t 0 * R.rhoSeq K j)) ^ 2 * ‖x j‖ ^ 2) < ε ^ 2 := by
    rw [← hsum_term.sum_add_tsum_nat_add N]
    have hhead : (∑ j ∈ Finset.range N,
        (1 - Real.exp (-max t 0 * R.rhoSeq K j)) ^ 2 * ‖x j‖ ^ 2) < ε ^ 2 / 2 := by
      have hm := hδ ht
      rw [hzero0, Real.dist_eq, sub_zero,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hm
      exact hm
    have htail_le :
        (∑' j : ℕ, (1 - Real.exp (-max t 0 * R.rhoSeq K (j + N))) ^ 2 * ‖x (j + N)‖ ^ 2) ≤
        ∑' j : ℕ, ‖x (j + N)‖ ^ 2 := by
      refine ((summable_nat_add_iff N).mpr hsum_term).tsum_le_tsum (fun j ↦ ?_)
        ((summable_nat_add_iff N).mpr hsum)
      have h0 : 0 < Real.exp (-max t 0 * R.rhoSeq K (j + N)) := Real.exp_pos _
      have h1 : Real.exp (-max t 0 * R.rhoSeq K (j + N)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right t 0)) (R.rhoSeq_pos K _).le)
      have hsq : (1 - Real.exp (-max t 0 * R.rhoSeq K (j + N))) ^ 2 ≤ 1 := by nlinarith
      exact mul_le_of_le_one_left (sq_nonneg _) hsq
    linarith
  have hlt_sq : ‖R.killedSemigroupOp K t f - f‖ ^ 2 < ε ^ 2 := hnorm_sq ▸ hsplit
  nlinarith [norm_nonneg (R.killedSemigroupOp K t f - f)]

/-! ### 3. Exponential Relaxation to $\nu^{(K)}$ in $L^2(\pi^{(K)})$ (Section 1.4) -/

/-- **Exponential relaxation to the QSD in $L^2(\pi^{(K)})$** (Section 1.4, line 417):
$\|e^{t \rho_0^{(K)}} S_t^{(K)} \psi - \langle \psi_0^{(K)}, \psi \rangle_{\pi^{(K)}}
\psi_0^{(K)}\|_{L^2(\pi^{(K)})} \le e^{-t(\rho_1^{(K)} - \rho_0^{(K)})} \|\psi\|_{L^2(\pi^{(K)})}$.
-/
theorem relaxation_to_qsd (K : ℕ+) {t : ℝ} (ht : 0 ≤ t) (ψ : Lp ℂ 2 (R.piMeasure K)) :
    ‖(Real.exp (t * R.rhoSeq K 0) : ℂ) • R.killedSemigroupOp K t ψ -
        ⟪R.psiVec K 0, ψ⟫_ℂ • R.psiVec K 0‖ ≤
      Real.exp (-t * (R.rhoSeq K 1 - R.rhoSeq K 0)) * ‖ψ‖ := by
  let w : Lp ℂ 2 (R.piMeasure K) :=
    (Real.exp (t * R.rhoSeq K 0) : ℂ) • R.killedSemigroupOp K t ψ -
      ⟪R.psiVec K 0, ψ⟫_ℂ • R.psiVec K 0
  let x : lp (fun _ : ℕ ↦ ℂ) 2 := (R.psiBasis K).repr ψ
  have hw_coord : ∀ j : ℕ,
      ((R.psiBasis K).repr w) j =
        if j = 0 then 0
        else (Real.exp (-t * (R.rhoSeq K j - R.rhoSeq K 0)) : ℂ) * x j := fun j ↦ by
    dsimp only [w]
    rw [map_sub, map_smul, map_smul, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_smul, Pi.sub_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      R.killedSemigroupOp_apply, LinearIsometryEquiv.apply_symm_apply, lp.diagonalCLM_apply]
    rcases eq_or_ne j 0 with rfl | hj
    · rw [← R.psiBasis_apply K 0, HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_same,
        mul_one, HilbertBasis.repr_apply_apply, R.psiBasis_apply]
      simp only [killedMultiplier, max_eq_left ht, ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.exp_add]
      have h0 : t * R.rhoSeq K 0 + -t * R.rhoSeq K 0 = 0 := by ring
      rw [h0, Real.exp_zero, Complex.ofReal_one, one_mul, sub_self]; simp
    · rw [← R.psiBasis_apply K 0, HilbertBasis.repr_self, lp.single_apply,
        Pi.single_eq_of_ne hj, mul_zero, sub_zero]
      simp only [hj, ite_false, killedMultiplier, max_eq_left ht, ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.exp_add, x]
      congr 3; ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← (R.psiBasis K).repr.norm_map, mul_pow, ← (R.psiBasis K).repr.norm_map]
  have hw_sq :=
    (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ((R.psiBasis K).repr w)).tsum_eq
  have hx_sq := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x).tsum_eq
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hw_sq hx_sq
  rw [← hw_sq, ← hx_sq, ← tsum_mul_left]
  have hsum_w : Summable (fun j : ℕ ↦ ‖((R.psiBasis K).repr w) j‖ ^ 2) :=
    (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ((R.psiBasis K).repr w)).summable.congr
      (fun j ↦ by simp [ENNReal.toReal_ofNat])
  have hsum_x : Summable (fun j : ℕ ↦ ‖x j‖ ^ 2) :=
    (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x).summable.congr
      (fun j ↦ by simp [ENNReal.toReal_ofNat])
  refine hsum_w.tsum_le_tsum (fun j ↦ ?_) (hsum_x.mul_left _)
  rw [hw_coord j]
  split_ifs with hj
  · simp [mul_nonneg (sq_nonneg _) (sq_nonneg _)]
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have hrho_le : R.rhoSeq K 1 ≤ R.rhoSeq K j := (R.rhoSeq_strictMono K).monotone hj1
    have hexp_le : Real.exp (-t * (R.rhoSeq K j - R.rhoSeq K 0)) ≤
        Real.exp (-t * (R.rhoSeq K 1 - R.rhoSeq K 0)) := by
      refine Real.exp_le_exp.mpr ?_
      have : R.rhoSeq K 1 - R.rhoSeq K 0 ≤ R.rhoSeq K j - R.rhoSeq K 0 := sub_le_sub_right hrho_le _
      nlinarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 2) (sq_nonneg _)

/-- Integral form of the QSD inner product $\langle \psi_0^{(K)}, \psi \rangle_{\pi^{(K)}} =
\langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}} \int \psi \, \mathrm{d}\nu^{(K)}$. -/
theorem relaxation_to_qsd_integral (K : ℕ+) (ψ : Lp ℂ 2 (R.piMeasure K)) :
    ⟪R.psiVec K 0, ψ⟫_ℂ =
      ((⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re : ℂ) *
        ∫ n, R.toFunPi K ψ n ∂(R.qsdMeasure K) := by
  let c : ℝ := (⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re
  obtain ⟨D, _, hD⟩ := R.exists_psiVec_zero_bounds K
  have hsum_pi : Summable (fun n : ℕ+ ↦ R.piWeight K n * ‖R.toFunPi K ψ n‖ ^ 2) :=
    (memℓp_two_iff_summable_norm_sqG.mp (lp.memℓp ((R.piSqrtEquiv K).symm ψ))).congr fun n ↦ by
      rw [R.piSqrtEquiv_symm_apply_eq_toFunPi, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (R.piWeight_pos K n).le]
  have hsum_qsd_sq : Summable (fun n : ℕ+ ↦ R.qsdWeight K n * ‖R.toFunPi K ψ n‖ ^ 2) :=
    (hsum_pi.mul_left (D / c)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (R.qsdWeight_pos K n).le (sq_nonneg _)) (fun n ↦ by
        rw [R.qsdWeight_def, div_eq_mul_inv, div_eq_mul_inv]
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hD n).2 (R.piWeight_pos K n).le)
          (inv_nonneg.mpr (R.inner_psiVec_zero_constOnePi_pos K).le)
        nlinarith [sq_nonneg ‖R.toFunPi K ψ n‖])
  have hsum_norm : Summable (fun n : ℕ+ ↦ R.qsdWeight K n * ‖R.toFunPi K ψ n‖) :=
    ((hsum_qsd_sq.add (R.summable_qsdWeight K)).div_const 2).of_nonneg_of_le
      (fun n ↦ mul_nonneg (R.qsdWeight_pos K n).le (norm_nonneg _)) (fun n ↦ by
        have hw_nn := (R.qsdWeight_pos K n).le; nlinarith [sq_nonneg (‖R.toFunPi K ψ n‖ - 1)])
  have hint : Integrable (R.toFunPi K ψ) (R.qsdMeasure K) := by
    rw [R.qsdMeasure_def K]
    refine integrable_sum_measure (fun n ↦ Integrable.smul_measure (integrable_dirac (by simp))
      ENNReal.ofReal_ne_top) (hsum_norm.congr fun n ↦ by
        rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (R.qsdWeight_pos K n).le,
          smul_eq_mul])
  rw [R.qsdMeasure_def K, integral_sum_measure hint, ← tsum_mul_left, R.inner_piMeasure_eq_tsum K]
  refine tsum_congr fun n ↦ ?_
  have hconj : starRingEnd ℂ (R.toFunPi K (R.psiVec K 0) n) =
      ((R.toFunPi K (R.psiVec K 0) n).re : ℂ) :=
    Complex.ext (by simp) (by simp [R.toFunPi_psiVec_im_eq_zero K 0 n])
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (R.qsdWeight_pos K n).le,
    Complex.real_smul, R.qsdWeight_def, div_eq_mul_inv, hconj]
  push_cast
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (R.inner_psiVec_zero_constOnePi_pos K).ne'
  dsimp only [c] at hc_ne ⊢; field_simp [hc_ne]

end BirthDeathRates

/-- Discrete weighted measure $\sum_{n \ge 1} w(n) \delta_n$ on $\mathbb{Z}_{>0}$. -/
def discreteWeightMeasure (w : ℕ+ → ℝ) : Measure ℕ+ :=
  Measure.sum fun n : ℕ+ ↦ ENNReal.ofReal (w n) • Measure.dirac n

lemma discreteWeightMeasure_def (w : ℕ+ → ℝ) :
    discreteWeightMeasure w = Measure.sum fun n : ℕ+ ↦ ENNReal.ofReal (w n) • Measure.dirac n := by
  rfl

lemma ae_discreteWeightMeasure_iff {w : ℕ+ → ℝ} (hw : ∀ n : ℕ+, 0 < w n)
    {α : Type*} {f g : ℕ+ → α} :
    f =ᵐ[discreteWeightMeasure w] g ↔ ∀ n : ℕ+, f n = g n := by
  refine ⟨fun hae n ↦ ?_, fun h ↦ Eventually.of_forall h⟩
  by_contra hne
  have hmem : n ∈ {x : ℕ+ | ¬f x = g x} := hne
  have hle := measure_mono (μ := discreteWeightMeasure w) (Set.singleton_subset_iff.mpr hmem)
  rw [ae_iff.mp hae, nonpos_iff_eq_zero, discreteWeightMeasure_def,
    Measure.sum_apply _ (measurableSet_singleton n), tsum_eq_single n (fun m hm ↦ by simp [hm])]
    at hle
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton n),
    smul_eq_mul, mul_one, ENNReal.ofReal_eq_zero] at hle
  exact (hw n).not_ge hle

lemma eLpNorm_discreteWeightMeasure_eq {w : ℕ+ → ℝ} (hw : ∀ n : ℕ+, 0 < w n) (g : ℕ+ → ℂ) :
    eLpNorm g 2 (discreteWeightMeasure w) =
      (∑' n : ℕ+, ENNReal.ofReal (w n * ‖g n‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (measurable_of_countable g).aestronglyMeasurable, ENNReal.toReal_ofNat,
    discreteWeightMeasure_def, lintegral_sum_measure]
  congr 1; exact tsum_congr fun n ↦ by
    rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable _), smul_eq_mul,
      ENNReal.ofReal_mul (hw n).le, ← ofReal_norm (g n),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]

lemma integrable_discreteWeightMeasure_iff {w : ℕ+ → ℝ} (hw : ∀ n : ℕ+, 0 < w n) (g : ℕ+ → ℂ) :
    Integrable g (discreteWeightMeasure w) ↔ Summable (fun n : ℕ+ ↦ w n * ‖g n‖) := by
  rw [discreteWeightMeasure_def, integrable_sum_measure_iff,
    and_iff_right (fun n ↦ Integrable.smul_measure (integrable_dirac (by simp))
      ENNReal.ofReal_ne_top)]
  exact summable_congr fun n ↦ by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw n).le, smul_eq_mul]

lemma integral_discreteWeightMeasure_eq_tsum {w : ℕ+ → ℝ} (hw : ∀ n : ℕ+, 0 < w n)
    {g : ℕ+ → ℂ} (hg : Integrable g (discreteWeightMeasure w)) :
    ∫ n, g n ∂(discreteWeightMeasure w) = ∑' n : ℕ+, (w n : ℂ) * g n := by
  rw [discreteWeightMeasure_def] at hg ⊢; rw [integral_sum_measure hg]; exact tsum_congr fun n ↦ by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw n).le, Complex.real_smul]

lemma lp_norm_sq_discreteWeightMeasure {w : ℕ+ → ℝ} (hw : ∀ n : ℕ+, 0 < w n)
    (g : Lp ℂ 2 (discreteWeightMeasure w)) :
    Summable (fun n : ℕ+ ↦ w n * ‖(g : ℕ+ → ℂ) n‖ ^ 2) ∧
      ‖g‖ ^ 2 = ∑' n : ℕ+, w n * ‖(g : ℕ+ → ℂ) n‖ ^ 2 := by
  have hfin : eLpNorm (g : ℕ+ → ℂ) 2 (discreteWeightMeasure w) < ⊤ := Lp.memLp g
  rw [eLpNorm_discreteWeightMeasure_eq hw] at hfin
  have hne : (∑' n : ℕ+, ENNReal.ofReal (w n * ‖(g : ℕ+ → ℂ) n‖ ^ 2)) ≠ ⊤ := fun htop ↦
    lt_irrefl ⊤ (by
      simpa only [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hfin)
  have hsum : Summable (fun n : ℕ+ ↦ w n * ‖(g : ℕ+ → ℂ) n‖ ^ 2) :=
    (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)).congr fun n ↦
      Real.coe_toNNReal _ (mul_nonneg (hw n).le (sq_nonneg _))
  have hnn : 0 ≤ ∑' n : ℕ+, w n * ‖(g : ℕ+ → ℂ) n‖ ^ 2 :=
    tsum_nonneg fun n ↦ mul_nonneg (hw n).le (sq_nonneg _)
  exact ⟨hsum, by
    rw [Lp.norm_def, eLpNorm_discreteWeightMeasure_eq hw,
      ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hw n).le (sq_nonneg _)) hsum,
      ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]⟩

lemma memLp_two_discreteWeightMeasure_of_summable {w : ℕ+ → ℝ} (hw : ∀ n : ℕ+, 0 < w n)
    {g : ℕ+ → ℂ} (hsum : Summable (fun n : ℕ+ ↦ w n * ‖g n‖ ^ 2)) :
    MemLp g 2 (discreteWeightMeasure w) := by
  rw [memLp_iff, eLpNorm_discreteWeightMeasure_eq hw,
    ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hw n).le (sq_nonneg _)) hsum,
    ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun n ↦ mul_nonneg (hw n).le (sq_nonneg _))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact ENNReal.ofReal_lt_top

lemma toLp_discreteWeightMeasure_apply {w : ℕ+ → ℝ} (hw : ∀ n : ℕ+, 0 < w n)
    {g : ℕ+ → ℂ} (hg : MemLp g 2 (discreteWeightMeasure w)) (n : ℕ+) :
    (hg.toLp g : ℕ+ → ℂ) n = g n := by
  have hae := hg.coeFn_toLp; rw [ae_discreteWeightMeasure_iff hw] at hae; exact hae n

lemma integrable_weightedMeasure_of_memLp2 {w : ℕ+ → ℝ} (hw : ∀ n : ℕ+, 0 < w n)
    (hsum_w : Summable w) (g : Lp ℂ 2 (discreteWeightMeasure w)) :
    Integrable (g : ℕ+ → ℂ) (discreteWeightMeasure w) := by
  rw [integrable_discreteWeightMeasure_iff hw]
  refine (((lp_norm_sq_discreteWeightMeasure hw g).1.add hsum_w).div_const 2).of_nonneg_of_le
    (fun n ↦ mul_nonneg (hw n).le (norm_nonneg _)) (fun n ↦ ?_)
  have hw_nn := (hw n).le; nlinarith [sq_nonneg (‖(g : ℕ+ → ℂ) n‖ - 1)]

end Papers.arxiv_2204_10748

end
