module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng and Christopher Felder,
"On Interpolation by Functions in \ell_A^p", arXiv:2210.05823 (v1),
https://arxiv.org/abs/2210.05823. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2210_05823.DualExtremals

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Continuity of Finite-to-Infinite Interpolation in $\ell^p_A$

Section 4 (`\label{cont}`, lines 654--770, building on Lemma 4.1 `\label{onemoretool}` from
`BirkhoffJames.lean` and the dual projections from `DualExtremals.lean`) of Raymond Cheng and
Christopher Felder, *On Interpolation by Functions in $\ell_A^p$* (`arXiv:2210.05823v1`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_05823.LpAnalytic.norm_finiteExtremalInterp_mul_norm_finiteDualExtremal`,
  `Papers.arxiv_2210_05823.LpAnalytic.normingDual_finiteExtremalInterp`,
  `Papers.arxiv_2210_05823.LpAnalytic.norm_extremalInterp_mul_norm_dualExtremal`,
  `Papers.arxiv_2210_05823.LpAnalytic.normingDual_extremalInterp`: finite and infinite norm and
  norming-dual identities `\eqref{normrel1}` and `\eqref{normrel2}`.
* `Papers.arxiv_2210_05823.LpAnalytic.hasExtremalInterp_iff_bddAbove_norm_finiteExtremalInterp`,
  `Papers.arxiv_2210_05823.LpAnalytic.hasExtremalInterp_iff_dualExtremal_ne_zero`,
  `Papers.arxiv_2210_05823.LpAnalytic.tendsto_finiteExtremalInterp_of_hasExtremalInterp`:
  Theorem 4.2, existence characterizations and $f_{j,N} \to f_j$.
* `Papers.arxiv_2210_05823.LpAnalytic.forall_hasExtremalInterp_iff_forall_infDist_pos`:
  Corollary 4.3, existence of all $f_j$ iff the evaluation kernels are minimal.
* `Papers.arxiv_2210_05823.LpAnalytic.uniform_infDist_pos_of_isLowerKernelBounded`:
  Proposition 4.4, `(LB)` implies uniform positive separation of normalized kernels.
* `Papers.arxiv_2210_05823.LpAnalytic.dualExtremalCoeff`,
  `Papers.arxiv_2210_05823.LpAnalytic.tendsto_dualExtremalCoeff_of_forall_infDist_pos`:
  Proposition 4.5, convergence of the dual projection coefficients $\gamma_k^{(j,N)}$.

## Source correspondence

* `Cheng_Felder_Interpolation.tex`, Section 4 (`\eqref{normrel1}`--`\eqref{normrel2}`, Corollary
  4.3, Propositions 4.4 and 4.5, lines 654--767).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_05823

open Complex Filter Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

namespace LpAnalytic

/-! ### Norm and Norming-Dual Relations (`\eqref{normrel1}`, `\eqref{normrel2}`) -/

section NormAndNormingDualRelations

private lemma weight_pos {q : ℝ} (hq : 0 < q) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    0 < (1 - ‖w‖ ^ q) ^ (1 / q) :=
  Real.rpow_pos_of_pos (sub_pos.mpr (Real.rpow_lt_one (norm_nonneg w) (mem_ball_zero_iff.mp hw)
    hq)) _

private lemma normingDual_eq_dualSignedPow_unit {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {f : LpAnalytic p} (hf : f ≠ 0) :
    normingDual hpq f = ((‖f‖⁻¹ : ℂ) • f).dualSignedPow hpq := by
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  rw [← Complex.ofReal_inv, dualSignedPow_smul,
    signedPow_ofReal_nonneg (inv_nonneg.mpr hf_pos.le) (sub_pos.mpr hpq.lt),
    Real.inv_rpow hf_pos.le, normingDual_def]
  rfl

private lemma norm_inv_rpow_smul_dualSignedPow {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {g : LpAnalytic q} (hg : g ≠ 0) :
    ‖(((‖g‖ ^ q)⁻¹ : ℝ) : ℂ) • g.dualSignedPow hpq.symm‖ = ‖g‖⁻¹ := by
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hg_pos.le q)),
    norm_dualSignedPow hpq.symm, ← Real.rpow_neg hg_pos.le,
    ← Real.rpow_add hg_pos, show -q + (q - 1) = -1 by ring, Real.rpow_neg_one]

private lemma weight_mul_inv_rpow_dualSignedPow_self {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {g m : LpAnalytic q}
    (hg : g ≠ 0) (hsplit : normEvalKernel q w hw = g + m)
    (hm : pairing m (g.dualSignedPow hpq.symm) = 0) :
    (((1 - ‖w‖ ^ q) ^ (1 / q) : ℝ) : ℂ) *
      ((((‖g‖ ^ q)⁻¹ : ℝ) : ℂ) • g.dualSignedPow hpq.symm) w = 1 := by
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hkern : pairing (g.dualSignedPow hpq.symm) (normEvalKernel q w hw) =
      ((‖g‖ ^ q : ℝ) : ℂ) := by
    rw [hsplit, pairing_add_right hpq, pairing_dualSignedPow_self hpq.symm, pairing_comm _ m, hm,
      add_zero]
  rw [pairing_normEvalKernel] at hkern
  have hgq_ne : ((‖g‖ ^ q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hg_pos q).ne'
  change (((1 - ‖w‖ ^ q) ^ (1 / q) : ℝ) : ℂ) *
      ((((‖g‖ ^ q)⁻¹ : ℝ) : ℂ) * (g.dualSignedPow hpq.symm) w) = 1
  rw [mul_left_comm, hkern, Complex.ofReal_inv, inv_mul_cancel₀ hgq_ne]

private lemma dualSignedPow_unit_eq_of_pairing_eq_one {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {f : LpAnalytic p} {g : LpAnalytic q} (hf : f ≠ 0) (hg : 0 < ‖g‖)
    (hpair : pairing f g = 1) (hnorm : ‖f‖ = ‖g‖⁻¹) :
    ((‖f‖⁻¹ : ℂ) • f).dualSignedPow hpq = (‖g‖⁻¹ : ℂ) • g := by
  let u : LpAnalytic q := (‖g‖⁻¹ : ℂ) • g
  have hu_norm : ‖u‖ ≤ 1 := by
    dsimp [u]; rw [norm_smul, norm_inv, Complex.norm_of_nonneg hg.le, inv_mul_cancel₀ hg.ne']
  have hu_pair : pairing f u = (‖f‖ : ℂ) := by
    dsimp [u]; rw [pairing_smul_right, hpair, mul_one, ← Complex.ofReal_inv, hnorm]
  have heq := (eq_normingDual_of_norm_le_one_of_pairing_eq_norm hpq hf hu_norm hu_pair).symm
  rwa [normingDual_eq_dualSignedPow_unit hpq hf] at heq

/-- Reciprocal norm identity $\|f_{j,N}\|_p \|g_{j,N}\|_q = 1$ for $j \le N$. -/
theorem norm_finiteExtremalInterp_mul_norm_finiteDualExtremal {p q : ℝ} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (hinj : Set.InjOn z (Set.Iic N)) {j : ℕ}
    (hj : j ≤ N) :
    ‖finiteExtremalInterp p q hpq N z hz hinj j‖ *
      ‖finiteDualExtremal q hpq.symm.lt N z hz j‖ = 1 := by
  let f := finiteExtremalInterp p q hpq N z hz hinj j
  let g := finiteDualExtremal q hpq.symm.lt N z hz j
  have hg_ne : g ≠ 0 := finiteDualExtremal_ne_zero hpq.symm.lt hz hinj hj
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  have h1 : 1 ≤ ‖f‖ * ‖g‖ := by
    have hp := pairing_finiteExtremalInterp_finiteDualExtremal hpq hz hinj hj
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖pairing f g‖ := by rw [hp]
      _ ≤ ‖f‖ * ‖g‖ := norm_pairing_le hpq f g
  let h : LpAnalytic p := (((‖g‖ ^ q)⁻¹ : ℝ) : ℂ) • g.dualSignedPow hpq.symm
  have h_orth : ∀ m ∈ finiteDualOtherSpan q N z hz j,
      pairing m (g.dualSignedPow hpq.symm) = 0 := fun m hm ↦
    (isBirkhoffOrthogonal_iff_pairing_dualSignedPow_eq_zero hpq.symm).mp
      (finiteDualExtremal_isBirkhoffOrthogonal hpq.symm.lt hz hj hm)
  have h_self : (((1 - ‖z j‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * h (z j) = 1 :=
    weight_mul_inv_rpow_dualSignedPow_self hpq (hz j hj) hg_ne
      (by dsimp [g]; rw [finiteDualExtremal_of_le hpq.symm.lt hz hj]; abel)
      (h_orth _ (finiteDualMetricProj_mem hpq.symm.lt hz hj))
  have h_zero : ∀ k ≤ N, k ≠ j → h (z k) = 0 := fun k hk hkj ↦ by
    have hk_pair := h_orth _ (normEvalKernel_mem_finiteDualOtherSpan q hz hk hkj)
    rw [pairing_comm, pairing_normEvalKernel] at hk_pair
    have hwt_ne : (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (weight_pos hpq.symm.pos (hz k hk)).ne'
    dsimp [h]; rw [(mul_eq_zero.mp hk_pair).resolve_left hwt_ne, mul_zero]
  have hf_le : ‖f‖ ≤ ‖g‖⁻¹ :=
    (finiteExtremalInterp_minNorm hpq hz hinj hj h_self h_zero).trans_eq
      (norm_inv_rpow_smul_dualSignedPow hpq hg_ne)
  exact le_antisymm ((mul_le_mul_of_nonneg_right hf_le hg_pos.le).trans_eq
    (inv_mul_cancel₀ hg_pos.ne')) h1

theorem norm_finiteExtremalInterp_eq_inv_norm_finiteDualExtremal {p q : ℝ} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (hinj : Set.InjOn z (Set.Iic N)) {j : ℕ}
    (hj : j ≤ N) :
    ‖finiteExtremalInterp p q hpq N z hz hinj j‖ =
      ‖finiteDualExtremal q hpq.symm.lt N z hz j‖⁻¹ :=
  eq_inv_of_mul_eq_one_left (norm_finiteExtremalInterp_mul_norm_finiteDualExtremal hpq hz hinj hj)

/-- Norming-dual relation `\eqref{normrel1}` for finite canonical interpolants:
$(f_{j,N} / \|f_{j,N}\|_p)^{\langle p - 1 \rangle} = g_{j,N} / \|g_{j,N}\|_q$. -/
theorem normingDual_finiteExtremalInterp {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1)
    (hinj : Set.InjOn z (Set.Iic N)) {j : ℕ} (hj : j ≤ N) :
    ((‖finiteExtremalInterp p q hpq N z hz hinj j‖⁻¹ : ℂ) •
      finiteExtremalInterp p q hpq N z hz hinj j).dualSignedPow hpq =
    (‖finiteDualExtremal q hpq.symm.lt N z hz j‖⁻¹ : ℂ) •
      finiteDualExtremal q hpq.symm.lt N z hz j :=
  dualSignedPow_unit_eq_of_pairing_eq_one hpq (finiteExtremalInterp_ne_zero hpq hz hinj hj)
    (norm_finiteDualExtremal_pos hpq.symm.lt hz hinj hj)
    (pairing_finiteExtremalInterp_finiteDualExtremal hpq hz hinj hj)
    (norm_finiteExtremalInterp_eq_inv_norm_finiteDualExtremal hpq hz hinj hj)

/-- Symmetric norming-dual relation `\eqref{normrel1}`:
$(g_{j,N} / \|g_{j,N}\|_q)^{\langle q - 1 \rangle} = f_{j,N} / \|f_{j,N}\|_p$. -/
theorem normingDual_finiteDualExtremal {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1)
    (hinj : Set.InjOn z (Set.Iic N)) {j : ℕ} (hj : j ≤ N) :
    ((‖finiteDualExtremal q hpq.symm.lt N z hz j‖⁻¹ : ℂ) •
      finiteDualExtremal q hpq.symm.lt N z hz j).dualSignedPow hpq.symm =
    (‖finiteExtremalInterp p q hpq N z hz hinj j‖⁻¹ : ℂ) •
      finiteExtremalInterp p q hpq N z hz hinj j := by
  rw [← normingDual_finiteExtremalInterp hpq hz hinj hj, dualSignedPow_dualSignedPow]

private lemma exists_infiniteInterp_of_dualExtremal_ne_zero {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j : ℕ}
    (hg_ne : dualExtremal q hpq.symm.lt z hz j ≠ 0) :
    let h : LpAnalytic p :=
      (((‖dualExtremal q hpq.symm.lt z hz j‖ ^ q)⁻¹ : ℝ) : ℂ) •
        (dualExtremal q hpq.symm.lt z hz j).dualSignedPow hpq.symm
    IsInfiniteInterpolantAt p q z j h ∧ ‖h‖ = ‖dualExtremal q hpq.symm.lt z hz j‖⁻¹ := by
  let g := dualExtremal q hpq.symm.lt z hz j
  let h : LpAnalytic p := (((‖g‖ ^ q)⁻¹ : ℝ) : ℂ) • g.dualSignedPow hpq.symm
  have h_orth : ∀ m ∈ dualOtherSpan q z hz j, pairing m (g.dualSignedPow hpq.symm) = 0 :=
    fun m hm ↦ (isBirkhoffOrthogonal_iff_pairing_dualSignedPow_eq_zero hpq.symm).mp
      (dualExtremal_isBirkhoffOrthogonal hpq.symm.lt hz j hm)
  refine ⟨isInfiniteInterpolantAt_iff.mpr ⟨?_, fun k hkj ↦ ?_⟩,
    norm_inv_rpow_smul_dualSignedPow hpq hg_ne⟩
  · exact weight_mul_inv_rpow_dualSignedPow_self hpq (hz j) hg_ne
      (by rw [dualExtremal_def]; abel) (h_orth _ (dualMetricProj_mem hpq.symm.lt hz j))
  · have hk_pair := h_orth _ (normEvalKernel_mem_dualOtherSpan q hz hkj)
    rw [pairing_comm, pairing_normEvalKernel] at hk_pair
    have hwt_ne : (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (weight_pos hpq.symm.pos (hz k)).ne'
    dsimp [h]; rw [(mul_eq_zero.mp hk_pair).resolve_left hwt_ne, mul_zero]

theorem dualExtremal_ne_zero_of_hasExtremalInterp {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j : ℕ}
    (hex : HasExtremalInterp p q z j) :
    dualExtremal q hpq.symm.lt z hz j ≠ 0 := fun h0 ↦ by
  have hp := pairing_extremalInterp_dualExtremal hpq hz hex
  rw [h0, pairing_zero_right] at hp; exact zero_ne_one hp

theorem norm_dualExtremal_pos_of_hasExtremalInterp {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j : ℕ}
    (hex : HasExtremalInterp p q z j) :
    0 < ‖dualExtremal q hpq.symm.lt z hz j‖ :=
  norm_pos_iff.mpr (dualExtremal_ne_zero_of_hasExtremalInterp hpq hz hex)

/-- Reciprocal norm identity $\|f_j\|_p \|g_j\|_q = 1$ when `HasExtremalInterp p q z j` holds. -/
theorem norm_extremalInterp_mul_norm_dualExtremal {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j : ℕ}
    (hex : HasExtremalInterp p q z j) :
    ‖extremalInterp p q hpq z hz j hex‖ * ‖dualExtremal q hpq.symm.lt z hz j‖ = 1 := by
  let f := extremalInterp p q hpq z hz j hex
  let g := dualExtremal q hpq.symm.lt z hz j
  have hg_ne : g ≠ 0 := dualExtremal_ne_zero_of_hasExtremalInterp hpq hz hex
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  have h1 : 1 ≤ ‖f‖ * ‖g‖ := by
    have hp := pairing_extremalInterp_dualExtremal hpq hz hex
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖pairing f g‖ := by rw [hp]
      _ ≤ ‖f‖ * ‖g‖ := norm_pairing_le hpq f g
  obtain ⟨hh_int, hh_norm⟩ := exists_infiniteInterp_of_dualExtremal_ne_zero hpq hz hg_ne
  have hf_le : ‖f‖ ≤ ‖g‖⁻¹ := (extremalInterp_minNorm hpq hz hex hh_int).trans_eq hh_norm
  exact le_antisymm ((mul_le_mul_of_nonneg_right hf_le hg_pos.le).trans_eq
    (inv_mul_cancel₀ hg_pos.ne')) h1

theorem norm_extremalInterp_eq_inv_norm_dualExtremal {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j : ℕ}
    (hex : HasExtremalInterp p q z j) :
    ‖extremalInterp p q hpq z hz j hex‖ = ‖dualExtremal q hpq.symm.lt z hz j‖⁻¹ :=
  eq_inv_of_mul_eq_one_left (norm_extremalInterp_mul_norm_dualExtremal hpq hz hex)

/-- Norming-dual relation `\eqref{normrel2}` for infinite canonical interpolants:
$(f_j / \|f_j\|_p)^{\langle p - 1 \rangle} = g_j / \|g_j\|_q$. -/
theorem normingDual_extremalInterp {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j : ℕ}
    (hex : HasExtremalInterp p q z j) :
    ((‖extremalInterp p q hpq z hz j hex‖⁻¹ : ℂ) •
      extremalInterp p q hpq z hz j hex).dualSignedPow hpq =
    (‖dualExtremal q hpq.symm.lt z hz j‖⁻¹ : ℂ) • dualExtremal q hpq.symm.lt z hz j :=
  dualSignedPow_unit_eq_of_pairing_eq_one hpq (extremalInterp_ne_zero hpq hz hex)
    (norm_dualExtremal_pos_of_hasExtremalInterp hpq hz hex)
    (pairing_extremalInterp_dualExtremal hpq hz hex)
    (norm_extremalInterp_eq_inv_norm_dualExtremal hpq hz hex)

/-- Symmetric norming-dual relation `\eqref{normrel2}`:
$(g_j / \|g_j\|_q)^{\langle q - 1 \rangle} = f_j / \|f_j\|_p$. -/
theorem normingDual_dualExtremal {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j : ℕ}
    (hex : HasExtremalInterp p q z j) :
    ((‖dualExtremal q hpq.symm.lt z hz j‖⁻¹ : ℂ) •
      dualExtremal q hpq.symm.lt z hz j).dualSignedPow hpq.symm =
    (‖extremalInterp p q hpq z hz j hex‖⁻¹ : ℂ) • extremalInterp p q hpq z hz j hex := by
  rw [← normingDual_extremalInterp hpq hz hex, dualSignedPow_dualSignedPow]

end NormAndNormingDualRelations

/-! ### Theorem 4.2 and Corollary 4.3 (Minimality Equivalence) -/

section ContinuityTheoremAndCorollary

/-- Part of **Theorem 4.2**: $f_j$ exists if and only if $g_j \ne 0$. -/
theorem hasExtremalInterp_iff_dualExtremal_ne_zero {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) :
    HasExtremalInterp p q z j ↔ dualExtremal q hpq.symm.lt z hz j ≠ 0 :=
  ⟨fun hex ↦ dualExtremal_ne_zero_of_hasExtremalInterp hpq hz hex,
    fun hg ↦ hasExtremalInterp_iff.mpr
      ⟨_, (exists_infiniteInterp_of_dualExtremal_ne_zero hpq hz hg).1⟩⟩

/-- **Theorem 4.2** (boundedness equivalence): $f_j$ exists if and only if
$\{\|f_{j,N}\|_p : N \in \mathbb{N}\}$ is bounded above. -/
theorem hasExtremalInterp_iff_bddAbove_norm_finiteExtremalInterp {p q : ℝ} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hinj : Function.Injective z) (j : ℕ) :
    HasExtremalInterp p q z j ↔
      BddAbove (Set.range fun N : ℕ ↦
        ‖finiteExtremalInterp p q hpq N z (fun k _ ↦ hz k) hinj.injOn j‖) := by
  constructor
  · intro hex
    refine ⟨‖extremalInterp p q hpq z hz j hex‖, ?_⟩
    rintro _ ⟨N, rfl⟩; dsimp only
    by_cases hj : j ≤ N
    · exact finiteExtremalInterp_minNorm hpq _ hinj.injOn hj
        (extremalInterp_apply_self hpq hz hex)
        fun k _ hkj ↦ extremalInterp_apply_of_ne hpq hz hex hkj
    · rw [finiteExtremalInterp_of_gt hpq _ _ (not_le.mp hj), norm_zero]; exact norm_nonneg _
  · rintro ⟨M, hM⟩
    rw [hasExtremalInterp_iff_dualExtremal_ne_zero hpq hz j]
    have hj_pos : 0 < ‖finiteExtremalInterp p q hpq j z (fun k _ ↦ hz k) hinj.injOn j‖ :=
      norm_finiteExtremalInterp_pos hpq (fun k _ ↦ hz k) hinj.injOn le_rfl
    have hM_pos : 0 < M := hj_pos.trans_le (hM ⟨j, rfl⟩)
    have hinv_le : ∀ᶠ N : ℕ in atTop,
        M⁻¹ ≤ ‖finiteDualExtremal q hpq.symm.lt N z (fun k _ ↦ hz k) j‖ := by
      filter_upwards [eventually_ge_atTop j] with N hjN
      have hfN_pos : 0 < ‖finiteExtremalInterp p q hpq N z (fun k _ ↦ hz k) hinj.injOn j‖ :=
        norm_finiteExtremalInterp_pos hpq _ hinj.injOn hjN
      have hge : ‖finiteDualExtremal q hpq.symm.lt N z (fun k _ ↦ hz k) j‖ =
          ‖finiteExtremalInterp p q hpq N z (fun k _ ↦ hz k) hinj.injOn j‖⁻¹ :=
        eq_inv_of_mul_eq_one_right (norm_finiteExtremalInterp_mul_norm_finiteDualExtremal hpq
          (fun k _ ↦ hz k) hinj.injOn hjN)
      rw [hge]; exact inv_anti₀ hfN_pos (hM ⟨N, rfl⟩)
    exact norm_pos_iff.mp ((inv_pos.mpr hM_pos).trans_le
      (ge_of_tendsto (tendsto_norm_finiteDualExtremal_atTop hpq.symm.lt hz j) hinv_le))

/-- **Theorem 4.2** (limit equivalence): $f_j$ exists if and only if
$\lim_{N \to \infty} \|f_{j,N}\|_p$ exists in $\mathbb{R}$. -/
theorem hasExtremalInterp_iff_exists_tendsto_norm_finiteExtremalInterp {p q : ℝ} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hinj : Function.Injective z) (j : ℕ) :
    HasExtremalInterp p q z j ↔
      ∃ L : ℝ, Tendsto (fun N : ℕ ↦
        ‖finiteExtremalInterp p q hpq N z (fun k _ ↦ hz k) hinj.injOn j‖) atTop (𝓝 L) := by
  rw [hasExtremalInterp_iff_bddAbove_norm_finiteExtremalInterp hpq hz hinj j]
  exact ⟨fun hbdd ↦ ⟨_, tendsto_atTop_ciSup
      (monotone_norm_finiteExtremalInterp hpq hz hinj j) hbdd⟩,
    fun ⟨_, hL⟩ ↦ hL.bddAbove_range⟩

/-- **Theorem 4.2** (norm convergence): whenever $f_j$ exists,
$f_{j,N} \to f_j$ in norm in $\ell^p_A$ as $N \to \infty$, proved via Lemma 4.1
(`tendsto_normingDual_of_tendsto_unit`). -/
theorem tendsto_finiteExtremalInterp_of_hasExtremalInterp {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hinj : Function.Injective z) (j : ℕ) (hex : HasExtremalInterp p q z j) :
    Tendsto (fun N : ℕ ↦ finiteExtremalInterp p q hpq N z (fun k _ ↦ hz k) hinj.injOn j)
      atTop (𝓝 (extremalInterp p q hpq z hz j hex)) := by
  let f := extremalInterp p q hpq z hz j hex
  let g := dualExtremal q hpq.symm.lt z hz j
  let fN : ℕ → LpAnalytic p := fun N ↦
    finiteExtremalInterp p q hpq N z (fun k _ ↦ hz k) hinj.injOn j
  let gN : ℕ → LpAnalytic q := fun N ↦ finiteDualExtremal q hpq.symm.lt N z (fun k _ ↦ hz k) j
  have hg_pos : 0 < ‖g‖ := norm_dualExtremal_pos_of_hasExtremalInterp hpq hz hex
  have hf_pos : 0 < ‖f‖ := norm_extremalInterp_pos hpq hz hex
  let v : ℕ → LpAnalytic q := fun n ↦ (‖gN (n + j)‖⁻¹ : ℂ) • gN (n + j)
  let v₀ : LpAnalytic q := (‖g‖⁻¹ : ℂ) • g
  have hv_unit : ∀ n : ℕ, ‖v n‖ = 1 := fun n ↦ by
    have hgn : 0 < ‖gN (n + j)‖ :=
      norm_finiteDualExtremal_pos hpq.symm.lt (fun k _ ↦ hz k) hinj.injOn (Nat.le_add_left j n)
    dsimp [v]; rw [norm_smul, norm_inv, Complex.norm_of_nonneg hgn.le, inv_mul_cancel₀ hgn.ne']
  have hv_lim : Tendsto v atTop (𝓝 v₀) := by
    have hg_lim := (tendsto_add_atTop_iff_nat j).mpr
      (tendsto_finiteDualExtremal_atTop hpq.symm.lt hz j)
    have hinv_lim : Tendsto (fun n ↦ (‖gN (n + j)‖⁻¹ : ℂ)) atTop (𝓝 (‖g‖⁻¹ : ℂ)) :=
      ((continuous_ofReal.tendsto _).comp hg_lim.norm).inv₀ (Complex.ofReal_ne_zero.mpr hg_pos.ne')
    exact hinv_lim.smul hg_lim
  have hdual := tendsto_normingDual_of_tendsto_unit hpq.symm hv_unit hv_lim
  have hunit_f_lim : Tendsto (fun n : ℕ ↦ (‖fN (n + j)‖⁻¹ : ℂ) • fN (n + j)) atTop
      (𝓝 ((‖f‖⁻¹ : ℂ) • f)) := by
    have hv_eq (n : ℕ) : normingDual hpq.symm (v n) = (‖fN (n + j)‖⁻¹ : ℂ) • fN (n + j) := by
      have hv_ne : v n ≠ 0 := fun h0 ↦ by have := hv_unit n; simp [h0] at this
      rw [normingDual_eq_dualSignedPow_unit hpq.symm hv_ne]
      simp only [hv_unit n, Complex.ofReal_one, inv_one, one_smul]
      exact normingDual_finiteDualExtremal hpq (fun k _ ↦ hz k) hinj.injOn (Nat.le_add_left j n)
    have hv₀_eq : normingDual hpq.symm v₀ = (‖f‖⁻¹ : ℂ) • f := by
      have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by have := hdual.1; simp [h0] at this
      rw [normingDual_eq_dualSignedPow_unit hpq.symm hv₀_ne]
      simp only [hdual.1, Complex.ofReal_one, inv_one, one_smul]
      exact normingDual_dualExtremal hpq hz hex
    simpa [hv_eq, hv₀_eq] using hdual.2
  have hf_norm_lim : Tendsto (fun n : ℕ ↦ (‖fN (n + j)‖ : ℂ)) atTop (𝓝 (‖f‖ : ℂ)) := by
    have hgn_norm : Tendsto (fun n : ℕ ↦ ‖gN (n + j)‖) atTop (𝓝 ‖g‖) :=
      (tendsto_add_atTop_iff_nat j).mpr (tendsto_norm_finiteDualExtremal_atTop hpq.symm.lt hz j)
    have hfn_norm : Tendsto (fun n : ℕ ↦ ‖fN (n + j)‖) atTop (𝓝 ‖f‖) := by
      have h1 : (fun n : ℕ ↦ ‖fN (n + j)‖) = fun n ↦ ‖gN (n + j)‖⁻¹ :=
        funext fun n ↦ norm_finiteExtremalInterp_eq_inv_norm_finiteDualExtremal hpq _
          hinj.injOn (Nat.le_add_left j n)
      have h2 : ‖f‖ = ‖g‖⁻¹ := norm_extremalInterp_eq_inv_norm_dualExtremal hpq hz hex
      rw [h1, h2]
      exact hgn_norm.inv₀ hg_pos.ne'
    exact (continuous_ofReal.tendsto _).comp hfn_norm
  have hshift_lim : Tendsto (fun n : ℕ ↦ fN (n + j)) atTop (𝓝 f) := by
    have hprod := hf_norm_lim.smul hunit_f_lim
    have heq_fN (n : ℕ) : (‖fN (n + j)‖ : ℂ) • ((‖fN (n + j)‖⁻¹ : ℂ) • fN (n + j)) =
        fN (n + j) := by
      have hfn_pos : 0 < ‖fN (n + j)‖ :=
        norm_finiteExtremalInterp_pos hpq _ hinj.injOn (Nat.le_add_left j n)
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hfn_pos.ne'), one_smul]
    have heq_f : (‖f‖ : ℂ) • ((‖f‖⁻¹ : ℂ) • f) = f := by
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hf_pos.ne'), one_smul]
    simpa [heq_fN, heq_f] using hprod
  exact (tendsto_add_atTop_iff_nat j).mp hshift_lim

private lemma infDist_evalKernel_eq_norm_mul {q : ℝ} [Fact (1 ≤ q)] {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) :
    Metric.infDist (evalKernel q (z j) (hz j))
        (Submodule.span ℂ
          {g : LpAnalytic q | ∃ k : ℕ, k ≠ j ∧ g = evalKernel q (z k) (hz k)} :
          Set (LpAnalytic q)) =
      ‖evalKernel q (z j) (hz j)‖ * Metric.infDist (normEvalKernel q (z j) (hz j))
        (Submodule.span ℂ
          {g : LpAnalytic q | ∃ k : ℕ, k ≠ j ∧ g = normEvalKernel q (z k) (hz k)} :
          Set (LpAnalytic q)) := by
  let S : Submodule ℂ (LpAnalytic q) := Submodule.span ℂ
    {g : LpAnalytic q | ∃ k : ℕ, k ≠ j ∧ g = normEvalKernel q (z k) (hz k)}
  rw [← span_normEvalKernel_eq_span_evalKernel q hz j]
  let c : ℝ := ‖evalKernel q (z j) (hz j)‖
  have hc_pos : 0 < c := norm_pos_iff.mpr (evalKernel_ne_zero q _ _)
  have hne : (S : Set (LpAnalytic q)).Nonempty := ⟨0, S.zero_mem⟩
  change Metric.infDist (evalKernel q (z j) (hz j)) (S : Set (LpAnalytic q)) =
    c * Metric.infDist (normEvalKernel q (z j) (hz j)) (S : Set _)
  refine le_antisymm ?_ ?_
  · rw [mul_comm, ← div_le_iff₀ hc_pos, Metric.le_infDist hne]
    intro y hy; rw [div_le_iff₀ hc_pos]
    have hle := Metric.infDist_le_dist_of_mem (x := (c : ℂ) • normEvalKernel q (z j) (hz j))
      (S.smul_mem (c : ℂ) hy)
    rw [dist_eq_norm, ← smul_sub, norm_smul, Complex.norm_of_nonneg hc_pos.le, mul_comm c] at hle
    rwa [dist_eq_norm, evalKernel_eq_norm_smul_normEvalKernel]
  · rw [Metric.le_infDist hne]
    intro m hm
    have hle := Metric.infDist_le_dist_of_mem (x := normEvalKernel q (z j) (hz j))
      (S.smul_mem ((c⁻¹ : ℝ) : ℂ) hm)
    rw [dist_eq_norm] at hle
    have heq : normEvalKernel q (z j) (hz j) - ((c⁻¹ : ℝ) : ℂ) • m =
        ((c⁻¹ : ℝ) : ℂ) • ((c : ℂ) • normEvalKernel q (z j) (hz j) - m) := by
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc_pos.ne',
        Complex.ofReal_one, one_smul]
    rw [heq, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)] at hle
    rw [dist_eq_norm, evalKernel_eq_norm_smul_normEvalKernel]
    exact (mul_le_mul_of_nonneg_left hle hc_pos.le).trans_eq
      (by rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul, coe_smul])

theorem hasExtremalInterp_iff_infDist_normEvalKernel_pos {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) :
    HasExtremalInterp p q z j ↔
      0 < Metric.infDist (normEvalKernel q (z j) (hz j))
        (Submodule.span ℂ
          {g : LpAnalytic q | ∃ k : ℕ, k ≠ j ∧ g = normEvalKernel q (z k) (hz k)} :
          Set (LpAnalytic q)) := by
  rw [hasExtremalInterp_iff_dualExtremal_ne_zero hpq hz j, ← norm_pos_iff,
    norm_dualExtremal_eq_infDist hpq.symm.lt hz j, dualOtherSpan_def,
    Submodule.topologicalClosure_coe, Metric.infDist_closure]

/-- **Corollary 4.3** (`Cheng_Felder_Interpolation.tex`, lines 694--701): the canonical infinite
interpolants $f_j$ exist for all $j \in \mathbb{N}$ if and only if the sequence
$\{\Lambda_{z_k}\}$ is minimal (topologically free) in $\ell^q_A$. -/
theorem forall_hasExtremalInterp_iff_forall_infDist_pos {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) :
    (∀ j : ℕ, HasExtremalInterp p q z j) ↔
      ∀ j : ℕ, 0 < Metric.infDist (evalKernel q (z j) (hz j))
        (Submodule.span ℂ
          {g : LpAnalytic q | ∃ k : ℕ, k ≠ j ∧ g = evalKernel q (z k) (hz k)} :
          Set (LpAnalytic q)) := by
  refine forall_congr' fun j ↦ ?_
  rw [hasExtremalInterp_iff_infDist_normEvalKernel_pos hpq hz j,
    infDist_evalKernel_eq_norm_mul hz j]
  exact (mul_pos_iff_of_pos_left (norm_pos_iff.mpr (evalKernel_ne_zero q _ _))).symm

end ContinuityTheoremAndCorollary

/-! ### Propositions 4.4 and 4.5: Uniform Separation and Coefficient Convergence -/

section UniformSeparationAndCoeffConvergence

private lemma mem_span_normEvalKernel_iff_exists_finsupp {q : ℝ} [Fact (1 ≤ q)] {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) (m : LpAnalytic q) :
    m ∈ Submodule.span ℂ
        {g : LpAnalytic q | ∃ k : ℕ, k ≠ j ∧ g = normEvalKernel q (z k) (hz k)} ↔
      ∃ c : ℕ →₀ ℂ, j ∉ c.support ∧
        m = c.sum fun k ck ↦ ck • normEvalKernel q (z k) (hz k) := by
  constructor
  · intro hm
    refine Submodule.span_induction (p := fun m _ ↦ ∃ c : ℕ →₀ ℂ, j ∉ c.support ∧
        m = c.sum fun k ck ↦ ck • normEvalKernel q (z k) (hz k)) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨k, hkj, rfl⟩
      exact ⟨Finsupp.single k 1, fun h ↦ hkj (Finset.mem_singleton.mp
        (Finsupp.support_single_subset h)).symm, by simp⟩
    · exact ⟨0, by simp, by simp⟩
    · rintro x y _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
      refine ⟨c₁ + c₂, fun h ↦ (Finset.mem_union.mp (Finsupp.support_add h)).elim hc₁ hc₂, ?_⟩
      let S : Finset ℕ := c₁.support ∪ c₂.support
      have hS (d : ℕ →₀ ℂ) (hd : d.support ⊆ S) :
          (d.sum fun k ck ↦ ck • normEvalKernel q (z k) (hz k)) =
            ∑ k ∈ S, d k • normEvalKernel q (z k) (hz k) :=
        Finsupp.sum_of_support_subset d hd _ fun _ _ ↦ zero_smul ℂ _
      rw [hS c₁ Finset.subset_union_left, hS c₂ Finset.subset_union_right,
        hS (c₁ + c₂) Finsupp.support_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Finsupp.add_apply, add_smul]
    · rintro a x _ ⟨c, hc, rfl⟩
      refine ⟨a • c, fun h ↦ hc (Finsupp.support_smul h), ?_⟩
      have hrhs : ((a • c).sum fun k ck ↦ ck • normEvalKernel q (z k) (hz k)) =
          ∑ k ∈ c.support, (a • c) k • normEvalKernel q (z k) (hz k) :=
        Finsupp.sum_of_support_subset _ Finsupp.support_smul _ fun _ _ ↦ zero_smul ℂ _
      rw [hrhs, Finsupp.sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Finsupp.smul_apply, smul_eq_mul, smul_smul]
  · rintro ⟨c, hc, rfl⟩
    exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, fun hkj ↦ hc (hkj ▸ hk), rfl⟩)

/-- **Proposition 4.4** (`Cheng_Felder_Interpolation.tex`, lines 708--723): condition `(LB)`
implies uniform positive separation between each normalized kernel $\hat\Lambda_{z_j}$ and
$\mathrm{span}\{\hat\Lambda_{z_k} : k \ne j\}$. -/
theorem uniform_infDist_pos_of_isLowerKernelBounded {q : ℝ} [Fact (1 ≤ q)] {z : ℕ → ℂ}
    {hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1} (hLB : IsLowerKernelBounded q z hz) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (j : ℕ) (m : LpAnalytic q),
      m ∈ Submodule.span ℂ
        {g : LpAnalytic q | ∃ k : ℕ, k ≠ j ∧ g = normEvalKernel q (z k) (hz k)} →
      δ ≤ ‖normEvalKernel q (z j) (hz j) - m‖ := by
  rcases isLowerKernelBounded_iff.mp hLB with ⟨_, C₁, hC₁, hC₁_le⟩
  refine ⟨C₁, hC₁, fun j m hm ↦ ?_⟩
  obtain ⟨c, hc_not, rfl⟩ := (mem_span_normEvalKernel_iff_exists_finsupp hz j m).mp hm
  let F : Finset ℕ := insert j c.support
  let u : ℕ → ℂ := fun k ↦ if k = j then 1 else -(c k)
  let b : ℕ →₀ ℂ := ∑ k ∈ F, Finsupp.single k
    (u k * ((‖evalKernel q (z k) (hz k)‖⁻¹ : ℝ) : ℂ))
  have hb_apply (k : ℕ) :
      b k = if k ∈ F then u k * ((‖evalKernel q (z k) (hz k)‖⁻¹ : ℝ) : ℂ) else 0 := by
    classical
    dsimp [b]; rw [Finset.sum_apply']
    by_cases hkF : k ∈ F
    · rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik])
        (fun hnot ↦ absurd hkF hnot), Finsupp.single_eq_same]
      simp only [hkF, ↓reduceIte]
    · rw [Finset.sum_eq_zero fun i hi ↦ by simp [show i ≠ k from fun h ↦ hkF (h ▸ hi)]]
      simp only [hkF, ↓reduceIte]
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have hj := congrArg (fun d : ℕ →₀ ℂ ↦ d j) h0
    have hinv_ne : ((‖evalKernel q (z j) (hz j)‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (evalKernel_ne_zero q _ _)))
    have hjF : j ∈ F := Finset.mem_insert_self j c.support
    rw [hb_apply] at hj
    simp only [hjF, ↓reduceIte, u, one_mul, Finsupp.coe_zero, Pi.zero_apply] at hj
    exact hinv_ne hj
  have hsub : b.support ⊆ F := by
    intro k hk; by_contra hnot
    exact (Finsupp.mem_support_iff.mp hk) (by rw [hb_apply]; simp only [hnot, ↓reduceIte])
  have hb_sum_eq : (b.sum fun k bk ↦ bk • evalKernel q (z k) (hz k)) =
      normEvalKernel q (z j) (hz j) - c.sum fun k ck ↦ ck • normEvalKernel q (z k) (hz k) := by
    change ∑ k ∈ b.support, b k • evalKernel q (z k) (hz k) = _
    rw [Finset.sum_subset hsub fun k _ hnot ↦ by
      rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]]
    have hterm (k : ℕ) (hk : k ∈ F) :
        b k • evalKernel q (z k) (hz k) = u k • normEvalKernel q (z k) (hz k) := by
      rw [hb_apply, normEvalKernel_def]; simp only [hk, ↓reduceIte]
      change (u k * ((‖evalKernel q (z k) (hz k)‖⁻¹ : ℝ) : ℂ)) • evalKernel q (z k) (hz k) =
        u k • ((‖evalKernel q (z k) (hz k)‖⁻¹ : ℝ) : ℂ) • evalKernel q (z k) (hz k)
      rw [smul_smul]
    rw [Finset.sum_congr rfl hterm, show F = insert j c.support from rfl,
      Finset.sum_insert hc_not]
    have hrem : (∑ k ∈ c.support, u k • normEvalKernel q (z k) (hz k)) =
        -(c.sum fun k ck ↦ ck • normEvalKernel q (z k) (hz k)) := by
      change _ = -∑ k ∈ c.support, c k • normEvalKernel q (z k) (hz k)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := fun h ↦ hc_not (h ▸ hk)
      simp [u, hkj, neg_smul]
    rw [show u j = 1 by simp [u], one_smul, hrem, ← sub_eq_add_neg]
  have hden_ge : 1 ≤ (b.sum fun k bk ↦ ‖bk‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q) := by
    have hq_pos : 0 < q := zero_lt_one.trans_le Fact.out
    have hsum_ge : 1 ≤ b.sum fun k bk ↦ ‖bk‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q := by
      change 1 ≤ ∑ k ∈ b.support, ‖b k‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q
      rw [Finset.sum_subset hsub fun k _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp hnot, norm_zero, Real.zero_rpow hq_pos.ne', zero_mul]]
      have hterm (k : ℕ) (hk : k ∈ F) :
          ‖b k‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q = ‖u k‖ ^ q := by
        have hk_pos : 0 < ‖evalKernel q (z k) (hz k)‖ := norm_pos_iff.mpr (evalKernel_ne_zero q _ _)
        rw [hb_apply]; simp only [hk, ↓reduceIte]
        rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hk_pos.le),
          Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr hk_pos.le), mul_assoc,
          ← Real.mul_rpow (inv_nonneg.mpr hk_pos.le) hk_pos.le,
          inv_mul_cancel₀ hk_pos.ne', Real.one_rpow, mul_one]
      rw [Finset.sum_congr rfl hterm, show F = insert j c.support from rfl,
        Finset.sum_insert hc_not, show ‖u j‖ ^ q = 1 by simp [u]]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
    simpa using Real.rpow_le_rpow zero_le_one hsum_ge (by positivity : 0 ≤ 1 / q)
  have hC := hC₁_le b hb_ne
  rw [hb_sum_eq, le_div_iff₀ (zero_lt_one.trans_le hden_ge)] at hC
  exact (le_mul_of_one_le_right hC₁.le hden_ge).trans hC

/-- Infimum formulation of **Proposition 4.4**: under `(LB)`,
$\inf_j \mathrm{dist}(\hat\Lambda_{z_j}, \mathscr{N}_j) > 0$. -/
theorem iInf_infDist_normEvalKernel_pos_of_isLowerKernelBounded {q : ℝ} [Fact (1 ≤ q)]
    {z : ℕ → ℂ} {hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1} (hLB : IsLowerKernelBounded q z hz) :
    0 < ⨅ j : ℕ, Metric.infDist (normEvalKernel q (z j) (hz j))
      (Submodule.span ℂ
        {g : LpAnalytic q | ∃ k : ℕ, k ≠ j ∧ g = normEvalKernel q (z k) (hz k)} :
        Set (LpAnalytic q)) := by
  obtain ⟨δ, hδ, hsep⟩ := uniform_infDist_pos_of_isLowerKernelBounded hLB
  refine hδ.trans_le (le_ciInf fun j ↦ (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr
    fun m hm ↦ by rw [dist_eq_norm]; exact hsep j m hm)

private lemma existsUnique_finiteDualMetricProj_coeffs (q : ℝ) [Fact (1 ≤ q)] (hq : 1 < q)
    (N : ℕ) (z : ℕ → ℂ) (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (hinj : Set.InjOn z (Set.Iic N))
    {j : ℕ} (hj : j ≤ N) :
    ∃! c : {m : Fin (N + 1) // m.1 ≠ j} → ℂ,
      finiteDualMetricProj q hq N z hz j = ∑ m : {m : Fin (N + 1) // m.1 ≠ j},
        c m • normEvalKernel q (z m.1.1) (hz m.1.1 (Nat.lt_succ_iff.mp m.1.isLt)) := by
  have hmem := finiteDualMetricProj_mem hq hz hj
  rw [finiteDualOtherSpan_def, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, hc.symm, fun c' hc' ↦ ?_⟩
  ext ⟨m, hm⟩
  let d : Fin (N + 1) → ℂ := fun k ↦ if hk : k.1 = j then 0 else c' ⟨k, hk⟩ - c ⟨k, hk⟩
  have hsum : ∑ k : Fin (N + 1), d k • normEvalKernel q (z k)
      (hz k (Nat.lt_succ_iff.mp k.isLt)) = 0 := by
    let jF : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have h1 := Finset.add_sum_erase Finset.univ
      (fun k : Fin (N + 1) ↦ d k • normEvalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt)))
      (Finset.mem_univ jF)
    have hj0 : d jF • normEvalKernel q (z jF) (hz jF (Nat.lt_succ_iff.mp jF.isLt)) = 0 := by
      simp [d, jF]
    have hdiff : (∑ k ∈ Finset.univ.erase jF, d k • normEvalKernel q (z k)
        (hz k (Nat.lt_succ_iff.mp k.isLt))) =
        (∑ m : {m : Fin (N + 1) // m.1 ≠ j},
          c' m • normEvalKernel q (z m.1.1) (hz m.1.1 (Nat.lt_succ_iff.mp m.1.isLt))) -
        (∑ m : {m : Fin (N + 1) // m.1 ≠ j},
          c m • normEvalKernel q (z m.1.1) (hz m.1.1 (Nat.lt_succ_iff.mp m.1.isLt))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_bij (fun k hk ↦ ⟨k, fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨k, hk⟩ _ ↦ ⟨k, Finset.mem_erase.mpr
          ⟨fun h ↦ hk (congrArg Fin.val h), Finset.mem_univ _⟩, rfl⟩)
        fun k hk ↦ by
          have hkj : k.1 ≠ j := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
          simp [d, hkj, sub_smul]
    rw [← h1, hj0, zero_add, hdiff, ← hc', hc, sub_self]
  have hd0 := Fintype.linearIndependent_iff.mp
    (linearIndependent_normEvalKernel q hz hinj) d hsum m
  simp only [d, hm, ↓reduceDIte, sub_eq_zero] at hd0; exact hd0

/-- Expansion coefficient $\gamma_k^{(j,N)}$ of the finite dual metric projection $m_{j,N}$,
uniquely determined via linear independence of $\{\hat\Lambda_{z_k}\}_{k=0}^N$, with
$\gamma_j^{(j,N)} = 1$ for $j \le N$ and $\gamma_k^{(j,N)} = 0$ for $k > N$ or $j > N$. -/
noncomputable def dualExtremalCoeff (q : ℝ) [Fact (1 ≤ q)] (hq : 1 < q) (N : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (hinj : Set.InjOn z (Set.Iic N)) (j k : ℕ) : ℂ :=
  if hj : j ≤ N then
    if hkj : k = j then 1
    else if hkN : k ≤ N then
      Classical.choose (existsUnique_finiteDualMetricProj_coeffs q hq N z hz hinj hj).exists
        ⟨⟨k, Nat.lt_succ_of_le hkN⟩, hkj⟩
    else 0
  else 0

theorem dualExtremalCoeff_self (q : ℝ) [Fact (1 ≤ q)] (hq : 1 < q) {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (hinj : Set.InjOn z (Set.Iic N)) {j : ℕ}
    (hj : j ≤ N) :
    dualExtremalCoeff q hq N z hz hinj j j = 1 := by
  rw [dualExtremalCoeff]; simp only [hj, ↓reduceDIte]

theorem dualExtremalCoeff_of_gt_right (q : ℝ) [Fact (1 ≤ q)] (hq : 1 < q) {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (hinj : Set.InjOn z (Set.Iic N)) (j : ℕ) {k : ℕ}
    (hk : N < k) :
    dualExtremalCoeff q hq N z hz hinj j k = 0 := by
  rw [dualExtremalCoeff]
  by_cases hj : j ≤ N
  · have hkj : k ≠ j := by omega
    simp only [hj, hkj, not_le.mpr hk, ↓reduceDIte]
  · simp only [hj, ↓reduceDIte]

theorem dualExtremalCoeff_of_gt_left (q : ℝ) [Fact (1 ≤ q)] (hq : 1 < q) {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (hinj : Set.InjOn z (Set.Iic N)) {j : ℕ}
    (hj : N < j) (k : ℕ) :
    dualExtremalCoeff q hq N z hz hinj j k = 0 := by
  rw [dualExtremalCoeff]; simp only [not_le.mpr hj, ↓reduceDIte]

theorem finiteDualExtremal_eq_sub_sum_dualExtremalCoeff {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q)
    {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hinj : Set.InjOn z (Set.Iic N))
    {j : ℕ} (hj : j ≤ N) :
    finiteDualExtremal q hq N z (fun k _ ↦ hz k) j = normEvalKernel q (z j) (hz j) -
      ∑ k ∈ (Finset.range (N + 1)).erase j,
        dualExtremalCoeff q hq N z (fun k _ ↦ hz k) hinj j k • normEvalKernel q (z k) (hz k) := by
  rw [finiteDualExtremal_of_le hq (fun k _ ↦ hz k) hj]; congr 1
  rw [Classical.choose_spec
    (existsUnique_finiteDualMetricProj_coeffs q hq N z (fun k _ ↦ hz k) hinj hj).exists]
  refine Finset.sum_bij (fun m _ ↦ m.1.1)
    (fun m _ ↦ Finset.mem_erase.mpr ⟨m.2, Finset.mem_range.mpr m.1.isLt⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext h))
    (fun k hk ↦ let hk_er := Finset.mem_erase.mp hk
      ⟨⟨⟨k, Finset.mem_range.mp hk_er.2⟩, hk_er.1⟩, Finset.mem_univ _, rfl⟩)
    fun m _ ↦ by
      have hm_le : m.1.1 ≤ N := Nat.lt_succ_iff.mp m.1.isLt
      have hm_ne : m.1.1 ≠ j := m.2
      rw [dualExtremalCoeff]; simp only [hj, hm_ne, hm_le, ↓reduceDIte]

/-- **Proposition 4.5** (`Cheng_Felder_Interpolation.tex`, lines 738--761): if every normalized
evaluation kernel has positive distance to the closed span of the remaining kernels, then the
dual projection coefficients $\gamma_k^{(j,N)}$ converge as $N \to \infty$ for all $j, k$. -/
theorem tendsto_dualExtremalCoeff_of_forall_infDist_pos {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q)
    {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hinj : Function.Injective z)
    (hmin : ∀ m : ℕ, 0 < Metric.infDist (normEvalKernel q (z m) (hz m))
      (dualOtherSpan q z hz m : Set (LpAnalytic q))) (j k : ℕ) :
    ∃ γ : ℂ, Tendsto (fun N : ℕ ↦
      dualExtremalCoeff q hq N z (fun m _ ↦ hz m) hinj.injOn j k) atTop (𝓝 γ) := by
  by_cases hkj : k = j
  · subst hkj
    refine ⟨1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop k] with N hNk
    exact (dualExtremalCoeff_self q hq (fun m _ ↦ hz m) hinj.injOn hNk).symm
  let γ : ℕ → ℂ := fun N ↦ dualExtremalCoeff q hq N z (fun m _ ↦ hz m) hinj.injOn j k
  let gN : ℕ → LpAnalytic q := fun N ↦ finiteDualExtremal q hq N z (fun m _ ↦ hz m) j
  let Mk : ℝ := Metric.infDist (normEvalKernel q (z k) (hz k))
    (dualOtherSpan q z hz k : Set (LpAnalytic q))
  have hMk_pos : 0 < Mk := hmin k
  have hbound : ∀ {M N : ℕ}, max j k ≤ M → M ≤ N → ‖γ N - γ M‖ * Mk ≤ ‖gN M - gN N‖ := by
    intro M N hM hMN
    have hjM : j ≤ M := (le_max_left j k).trans hM
    have hkN : k ≤ N := (le_max_right j k).trans (hM.trans hMN)
    have hgM := finiteDualExtremal_eq_sub_sum_dualExtremalCoeff hq hz hinj.injOn hjM
    have hgN := finiteDualExtremal_eq_sub_sum_dualExtremalCoeff hq hz hinj.injOn (hjM.trans hMN)
    have hsumM : (∑ m ∈ (Finset.range (M + 1)).erase j,
          dualExtremalCoeff q hq M z (fun m _ ↦ hz m) hinj.injOn j m •
            normEvalKernel q (z m) (hz m)) =
        ∑ m ∈ (Finset.range (N + 1)).erase j,
          dualExtremalCoeff q hq M z (fun m _ ↦ hz m) hinj.injOn j m •
            normEvalKernel q (z m) (hz m) := by
      refine Finset.sum_subset (Finset.erase_subset_erase j
        (Finset.range_mono (Nat.succ_le_succ hMN))) fun m hm hnot ↦ ?_
      have hm_gt : M < m := by
        by_contra hle; apply hnot
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm).1,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle))⟩
      rw [dualExtremalCoeff_of_gt_right q hq (fun m _ ↦ hz m) hinj.injOn j hm_gt, zero_smul]
    have hdiff : gN M - gN N = ∑ m ∈ (Finset.range (N + 1)).erase j,
        (dualExtremalCoeff q hq N z (fun m _ ↦ hz m) hinj.injOn j m -
          dualExtremalCoeff q hq M z (fun m _ ↦ hz m) hinj.injOn j m) •
          normEvalKernel q (z m) (hz m) := by
      dsimp [gN]; rw [hgM, hgN, hsumM, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ (sub_smul _ _ _).symm
    have hk_mem : k ∈ (Finset.range (N + 1)).erase j :=
      Finset.mem_erase.mpr ⟨hkj, Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)⟩
    rw [(Finset.add_sum_erase ((Finset.range (N + 1)).erase j) (fun m ↦
      (dualExtremalCoeff q hq N z (fun m _ ↦ hz m) hinj.injOn j m -
        dualExtremalCoeff q hq M z (fun m _ ↦ hz m) hinj.injOn j m) •
        normEvalKernel q (z m) (hz m)) hk_mem).symm] at hdiff
    let Srem : LpAnalytic q := ∑ m ∈ ((Finset.range (N + 1)).erase j).erase k,
      (dualExtremalCoeff q hq N z (fun m _ ↦ hz m) hinj.injOn j m -
        dualExtremalCoeff q hq M z (fun m _ ↦ hz m) hinj.injOn j m) •
        normEvalKernel q (z m) (hz m)
    have hSrem_mem : Srem ∈ dualOtherSpan q z hz k := Submodule.sum_mem _ fun m hm ↦
      (dualOtherSpan q z hz k).smul_mem _
        (normEvalKernel_mem_dualOtherSpan q hz (Finset.mem_erase.mp hm).1)
    rcases eq_or_ne (γ N - γ M) 0 with hc0 | hc_ne
    · rw [hc0, norm_zero, zero_mul]; exact norm_nonneg _
    · have hmem' : -((γ N - γ M)⁻¹) • Srem ∈ dualOtherSpan q z hz k :=
        (dualOtherSpan q z hz k).smul_mem _ hSrem_mem
      have hdist := Metric.infDist_le_dist_of_mem (x := normEvalKernel q (z k) (hz k)) hmem'
      have hsub_eq : normEvalKernel q (z k) (hz k) - (-((γ N - γ M)⁻¹) • Srem) =
          (γ N - γ M)⁻¹ • (gN M - gN N) := by
        rw [hdiff]; dsimp [γ, Srem]
        rw [smul_add, smul_smul, inv_mul_cancel₀ hc_ne, one_smul, neg_smul, sub_neg_eq_add]
      rw [dist_eq_norm, hsub_eq, norm_smul, norm_inv] at hdist
      rw [mul_comm]
      exact (le_inv_mul_iff₀' (norm_pos_iff.mpr hc_ne)).mp hdist
  have hcauchy_g : CauchySeq gN := (tendsto_finiteDualExtremal_atTop hq hz j).cauchySeq
  have hcauchy_γ : CauchySeq γ := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hcauchy_g (ε * Mk) (mul_pos hε hMk_pos)
    refine ⟨max N₀ (max j k), fun m hm n hn ↦ ?_⟩
    have hm₀ : N₀ ≤ m := (le_max_left _ _).trans hm
    have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
    have hgn_lt : ‖gN m - gN n‖ < ε * Mk := by simpa [dist_eq_norm] using hN₀ m hm₀ n hn₀
    rcases le_total m n with hmn | hnm
    · have hle := hbound ((le_max_right _ _).trans hm) hmn
      rw [dist_eq_norm, norm_sub_rev]
      exact lt_of_mul_lt_mul_right (hle.trans_lt hgn_lt) hMk_pos.le
    · have hle := hbound ((le_max_right _ _).trans hn) hnm
      rw [dist_eq_norm]
      exact lt_of_mul_lt_mul_right (hle.trans_lt (by rwa [norm_sub_rev])) hMk_pos.le
  exact cauchySeq_tendsto_of_complete hcauchy_γ

end UniformSeparationAndCoeffConvergence

end LpAnalytic

end Papers.arxiv_2210_05823

end
