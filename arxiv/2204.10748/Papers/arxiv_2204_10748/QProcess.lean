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
public import Papers.arxiv_2204_10748.DiscreteSpectrum
public import Papers.arxiv_2204_10748.GroundStatePositivity
public import Papers.arxiv_2204_10748.KilledSemigroup
public import Papers.arxiv_2204_10748.Models

/-!
# $Q$-Process Invariant Measure, Semigroup Relaxation, and Correlation Decay

This module formalizes Section 1.4 (lines 410–448) of Chazottes–Collet–Méléard
(`arXiv:2204.10748v1`), building on the ground-state bounds, QSD measure $\nu^{(K)}$, spectral
semigroup $S_t^{(K)}$, and weighted $L^2$ equivalence infrastructure in
`Papers.«arxiv-2204.10748».GroundStatePositivity` and
`Papers.«arxiv-2204.10748».KilledSemigroup`:

* The $Q$-process invariant measure $\mathfrak{m}^{(K)}$ (`qProcessMeasure`) and normalized
  probability measure (`qProcessProbMeasure`);
* The scaled unitary equivalence $L^2(\mathfrak{m}^{(K)}) \simeq_L L^2(\pi^{(K)})$
  (`qProcessEquivPi`) and the $Q$-process Markov semigroup $R_t^{(K)}$ (`qProcessSemigroupOp`);
* $L^2(\mathfrak{m}^{(K)})$ exponential relaxation (`qProcess_relaxation`) and repaired
  correlation decay bounds (`qProcess_correlation_decay`, `qProcessProb_correlation_decay`);
* A compiling counterexample on `logisticRates` to the omitted normalization factor
  $\langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}}$ in the unnormalized correlation formula
  (`logisticRates_qProcess_literal_line444_counterexample`).

## Main declarations

* `Papers.«arxiv-2204.10748».BirthDeathRates.qProcessWeight`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.qProcessMeasure`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.qProcessProbWeight`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.qProcessProbMeasure`: $Q$-process invariant measure
  and normalized probability measure.
* `Papers.«arxiv-2204.10748».BirthDeathRates.toFunPiQ`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.constOneQ`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.norm_sq_qProcessMeasure_eq_tsum`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.qProcessEquivPi`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.qProcessSemigroupOp`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.qProcessSemigroupOp_constOneQ`: weighted $L^2$
  equivalence and $Q$-process Markov semigroup.
* `Papers.«arxiv-2204.10748».BirthDeathRates.qProcess_relaxation`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.qProcess_correlation_decay`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.qProcessProb_correlation_decay`,
  `Papers.«arxiv-2204.10748».logisticRates_qProcess_literal_line444_counterexample`: relaxation,
  repaired correlation decay, and counterexample to the literal unnormalized formula.

## Source correspondence

* Section 1.4 (lines 410–448): `BirthDeathRates.qProcessWeight`,
  `BirthDeathRates.qProcessMeasure`, `BirthDeathRates.qProcessProbWeight`,
  `BirthDeathRates.qProcessProbMeasure`, `BirthDeathRates.toFunPiQ`, `BirthDeathRates.constOneQ`,
  `BirthDeathRates.norm_sq_qProcessMeasure_eq_tsum`, `BirthDeathRates.qProcessEquivPi`,
  `BirthDeathRates.qProcessSemigroupOp`, `BirthDeathRates.qProcessSemigroupOp_constOneQ`,
  `BirthDeathRates.qProcess_relaxation`, `BirthDeathRates.qProcess_correlation_decay`,
  `BirthDeathRates.qProcessProb_correlation_decay`,
  `logisticRates_qProcess_literal_line444_counterexample`.

## Formalization Notes

* In Section 1.4 (lines 430–447 of `arXiv:2204.10748v1`), the measure $\mathfrak{m}^{(K)}$ is
  defined by $\mathfrak{m}^{(K)}(g) = \nu^{(K)}(\psi_0^{(K)} g)$, which has total mass
  $\mathfrak{m}^{(K)}(\mathbf{1}) = \langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}}^{-1}
  \ne 1$ in general (since $\|\psi_0^{(K)}\|_{L^2(\pi^{(K)})} = 1$). Consequently, the
  unnormalized correlation inequality in lines 444–446 omits the factor
  $\langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}}$ in front of
  $\int g_1\,\mathrm{d}\mathfrak{m}^{(K)} \int g_2\,\mathrm{d}\mathfrak{m}^{(K)}$. As shown by
  `logisticRates_qProcess_literal_line444_counterexample`, for the logistic model with
  $b(x) = 2x$, $d(x) = x(1 + x)$, $K = 1$, and $g_1 = g_2 = \mathbf{1}$, we have
  $\langle \psi_0^{(1)}, \mathbf{1} \rangle_{\pi^{(1)}} \in (0, 1)$, so the left-hand side of
  the literal formula is a strictly positive constant independent of $t > 0$ while the right-hand
  side decays exponentially to $0$. The repaired bound holds with factor
  $\langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}}$ under $\mathfrak{m}^{(K)}$
  (`qProcess_correlation_decay`) and with factor $1$ under the normalized probability measure
  $\langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}} \mathfrak{m}^{(K)}$
  (`qProcessProb_correlation_decay`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal
open scoped Papers.arxiv_2204_10748

namespace Papers.arxiv_2204_10748

section LocalHelpers

private def pnatOfNatQ (k : ℕ) : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩

private def natEquivPNatQ : ℕ ≃ ℕ+ where
  toFun := pnatOfNatQ
  invFun n := (n : ℕ) - 1
  left_inv k := by simp [pnatOfNatQ]
  right_inv n := PNat.eq (Nat.sub_add_cancel n.pos)

private lemma tsum_pnat_eq_tsum_natQ {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : ℕ+ → E) : ∑' n : ℕ+, f n = ∑' k : ℕ, f (pnatOfNatQ k) :=
  (natEquivPNatQ.tsum_eq f).symm

private lemma summable_pnat_iff_natQ {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℕ+ → E} : Summable f ↔ Summable (fun k : ℕ ↦ f (pnatOfNatQ k)) :=
  (natEquivPNatQ.summable_iff (f := f)).symm

private lemma lp_norm_sq_of_eq_dwmQ {μ : Measure ℕ+} {w : ℕ+ → ℝ} (hw : ∀ n : ℕ+, 0 < w n)
    (hμ : μ = discreteWeightMeasure w) (g : Lp ℂ 2 μ) :
    Summable (fun n : ℕ+ ↦ w n * ‖(g : ℕ+ → ℂ) n‖ ^ 2) ∧
      ‖g‖ ^ 2 = ∑' n : ℕ+, w n * ‖(g : ℕ+ → ℂ) n‖ ^ 2 := by
  subst hμ; exact lp_norm_sq_discreteWeightMeasure hw g

end LocalHelpers

namespace BirthDeathRates

variable (R : BirthDeathRates)

private lemma psiVec_zero_conj_eq_reQ (K : ℕ+) (n : ℕ+) :
    starRingEnd ℂ (R.toFunPi K (R.psiVec K 0) n) = ((R.toFunPi K (R.psiVec K 0) n).re : ℂ) :=
  Complex.ext (by simp) (by simp [R.toFunPi_psiVec_im_eq_zero K 0 n])

private lemma psiVec_zero_eq_reQ (K : ℕ+) (n : ℕ+) :
    R.toFunPi K (R.psiVec K 0) n = ((R.toFunPi K (R.psiVec K 0) n).re : ℂ) :=
  Complex.ext rfl (by simp [R.toFunPi_psiVec_im_eq_zero K 0 n])

/-! ### 1. The $Q$-Process Invariant Measure, Semigroup, and Correlation Decay (Section 1.4) -/

section QProcess

/-- Pointwise weights $\mathfrak{m}^{(K)}(\{n\}) = \nu^{(K)}(\{n\}) \psi_0^{(K)}(n) =
\frac{\pi_n^{(K)} \psi_0^{(K)}(n)^2}{\langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}}}$
of the $Q$-process invariant measure (Section 1.4, line 430). -/
def qProcessWeight (K : ℕ+) (n : ℕ+) : ℝ :=
  R.qsdWeight K n * (R.toFunPi K (R.psiVec K 0) n).re

lemma qProcessWeight_def (K : ℕ+) (n : ℕ+) :
    R.qProcessWeight K n = R.qsdWeight K n * (R.toFunPi K (R.psiVec K 0) n).re := by rfl

lemma qProcessWeight_pos (K : ℕ+) (n : ℕ+) : 0 < R.qProcessWeight K n :=
  mul_pos (R.qsdWeight_pos K n) (R.psiVec_zero_re_pos K n)

theorem summable_qProcessWeight (K : ℕ+) : Summable (R.qProcessWeight K) :=
  ((Complex.reCLM.summable
    (R.summable_piWeight_mul_conj_mul K (R.psiVec K 0) (R.psiVec K 0))).div_const
      (⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re).congr fun n ↦ by
    change (R.piWeight K n * starRingEnd ℂ (R.toFunPi K (R.psiVec K 0) n) *
      R.toFunPi K (R.psiVec K 0) n).re / (⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re = _
    rw [R.qProcessWeight_def, R.qsdWeight_def, div_eq_mul_inv, div_eq_mul_inv,
      R.psiVec_zero_conj_eq_reQ, R.psiVec_zero_eq_reQ]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]; ring

/-- Total mass of $\mathfrak{m}^{(K)}$: $\mathfrak{m}^{(K)}(\mathbf{1}) =
\langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}}^{-1}$. -/
@[simp, grind =]
theorem tsum_qProcessWeight (K : ℕ+) :
    ∑' n : ℕ+, R.qProcessWeight K n = ((⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re)⁻¹ := by
  have htsum : ∑' n : ℕ+, R.qProcessWeight K n =
      (⟪R.psiVec K 0, R.psiVec K 0⟫_ℂ).re * ((⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re)⁻¹ := by
    rw [R.inner_piMeasure_eq_tsum K,
      Complex.re_tsum (R.summable_piWeight_mul_conj_mul K (R.psiVec K 0) (R.psiVec K 0)),
      ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    rw [R.qProcessWeight_def, R.qsdWeight_def, div_eq_mul_inv, R.psiVec_zero_conj_eq_reQ,
      R.psiVec_zero_eq_reQ]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]; ring
  rw [htsum, ← R.psiBasis_apply K 0, orthonormal_iff_ite.mp (R.psiBasis K).orthonormal]; simp

/-- The $Q$-process invariant measure $\mathfrak{m}^{(K)}$ on $\mathbb{Z}_{>0}$
(Section 1.4, line 430). -/
def qProcessMeasure (K : ℕ+) : Measure ℕ+ :=
  Measure.sum fun n : ℕ+ ↦ ENNReal.ofReal (R.qProcessWeight K n) • Measure.dirac n

lemma qProcessMeasure_def (K : ℕ+) :
    R.qProcessMeasure K =
      Measure.sum fun n : ℕ+ ↦ ENNReal.ofReal (R.qProcessWeight K n) • Measure.dirac n := by rfl

private lemma qProcessMeasure_eq_dwm (K : ℕ+) :
    R.qProcessMeasure K = discreteWeightMeasure (R.qProcessWeight K) := by
  rw [R.qProcessMeasure_def K, discreteWeightMeasure_def]

/-- Normalized probability weights $\pi_n^{(K)} \psi_0^{(K)}(n)^2$ of the $Q$-process
stationary distribution. -/
def qProcessProbWeight (K : ℕ+) (n : ℕ+) : ℝ :=
  R.piWeight K n * (R.toFunPi K (R.psiVec K 0) n).re ^ 2

lemma qProcessProbWeight_def (K : ℕ+) (n : ℕ+) :
    R.qProcessProbWeight K n = R.piWeight K n * (R.toFunPi K (R.psiVec K 0) n).re ^ 2 := by rfl

lemma qProcessProbWeight_pos (K : ℕ+) (n : ℕ+) : 0 < R.qProcessProbWeight K n :=
  mul_pos (R.piWeight_pos K n) (sq_pos_of_pos (R.psiVec_zero_re_pos K n))

theorem summable_qProcessProbWeight (K : ℕ+) : Summable (R.qProcessProbWeight K) :=
  (Complex.reCLM.summable
    (R.summable_piWeight_mul_conj_mul K (R.psiVec K 0) (R.psiVec K 0))).congr fun n ↦ by
    change (R.piWeight K n * starRingEnd ℂ (R.toFunPi K (R.psiVec K 0) n) *
      R.toFunPi K (R.psiVec K 0) n).re = _
    rw [R.qProcessProbWeight_def, R.psiVec_zero_conj_eq_reQ, R.psiVec_zero_eq_reQ]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]; ring

@[simp, grind =]
theorem tsum_qProcessProbWeight (K : ℕ+) : ∑' n : ℕ+, R.qProcessProbWeight K n = 1 := by
  have htsum : ∑' n : ℕ+, R.qProcessProbWeight K n = (⟪R.psiVec K 0, R.psiVec K 0⟫_ℂ).re := by
    rw [R.inner_piMeasure_eq_tsum K,
      Complex.re_tsum (R.summable_piWeight_mul_conj_mul K (R.psiVec K 0) (R.psiVec K 0))]
    refine tsum_congr fun n ↦ ?_
    rw [R.qProcessProbWeight_def, R.psiVec_zero_conj_eq_reQ, R.psiVec_zero_eq_reQ]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]; ring
  rw [htsum, ← R.psiBasis_apply K 0, orthonormal_iff_ite.mp (R.psiBasis K).orthonormal]; simp

/-- Normalized $Q$-process invariant probability measure
$\langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}} \mathfrak{m}^{(K)}$ on $\mathbb{Z}_{>0}$. -/
def qProcessProbMeasure (K : ℕ+) : Measure ℕ+ :=
  Measure.sum fun n : ℕ+ ↦ ENNReal.ofReal (R.qProcessProbWeight K n) • Measure.dirac n

lemma qProcessProbMeasure_def (K : ℕ+) :
    R.qProcessProbMeasure K =
      Measure.sum fun n : ℕ+ ↦ ENNReal.ofReal (R.qProcessProbWeight K n) • Measure.dirac n := by
  rfl

instance isProbabilityMeasure_qProcessProbMeasure (K : ℕ+) :
    IsProbabilityMeasure (R.qProcessProbMeasure K) := by
  refine ⟨?_⟩
  rw [R.qProcessProbMeasure_def K, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (R.qProcessProbWeight_pos K n).le)
      (R.summable_qProcessProbWeight K),
    R.tsum_qProcessProbWeight K, ENNReal.ofReal_one]

private lemma ae_qProcessMeasure_iff_forall (K : ℕ+) {α : Type*} {f g : ℕ+ → α} :
    f =ᵐ[R.qProcessMeasure K] g ↔ ∀ n : ℕ+, f n = g n := by
  rw [R.qProcessMeasure_eq_dwm K]; exact ae_discreteWeightMeasure_iff (R.qProcessWeight_pos K)

/-- Pointwise evaluation on `Lp ℂ 2 (R.qProcessMeasure K)`. -/
def toFunPiQ (K : ℕ+) (g : Lp ℂ 2 (R.qProcessMeasure K)) (n : ℕ+) : ℂ := (g : ℕ+ → ℂ) n

lemma toFunPiQ_def (K : ℕ+) (g : Lp ℂ 2 (R.qProcessMeasure K)) (n : ℕ+) :
    R.toFunPiQ K g n = (g : ℕ+ → ℂ) n := by rfl

lemma toFunPiQ_ext (K : ℕ+) {g₁ g₂ : Lp ℂ 2 (R.qProcessMeasure K)}
    (h : ∀ n : ℕ+, R.toFunPiQ K g₁ n = R.toFunPiQ K g₂ n) : g₁ = g₂ := by
  apply Lp.ext; rw [R.ae_qProcessMeasure_iff_forall K]; exact h

@[simp, grind =]
lemma toFunPiQ_add (K : ℕ+) (g₁ g₂ : Lp ℂ 2 (R.qProcessMeasure K)) (n : ℕ+) :
    R.toFunPiQ K (g₁ + g₂) n = R.toFunPiQ K g₁ n + R.toFunPiQ K g₂ n := by
  have hae := Lp.coeFn_add g₁ g₂; rw [R.ae_qProcessMeasure_iff_forall K] at hae; exact hae n

@[simp, grind =]
lemma toFunPiQ_smul (K : ℕ+) (c : ℂ) (g : Lp ℂ 2 (R.qProcessMeasure K)) (n : ℕ+) :
    R.toFunPiQ K (c • g) n = c * R.toFunPiQ K g n := by
  have hae := Lp.coeFn_smul c g; rw [R.ae_qProcessMeasure_iff_forall K] at hae; exact hae n

private lemma memLp_constOneQ (K : ℕ+) :
    MemLp (fun _ : ℕ+ ↦ (1 : ℂ)) 2 (R.qProcessMeasure K) := by
  rw [R.qProcessMeasure_eq_dwm K]
  exact memLp_two_discreteWeightMeasure_of_summable (R.qProcessWeight_pos K)
    (by simpa using R.summable_qProcessWeight K)

/-- The constant function $\mathbf{1}$ in $L^2(\mathfrak{m}^{(K)}; \mathbb{C})$. -/
def constOneQ (K : ℕ+) : Lp ℂ 2 (R.qProcessMeasure K) :=
  (R.memLp_constOneQ K).toLp (fun _ ↦ (1 : ℂ))

@[simp, grind =]
lemma toFunPiQ_constOneQ (K : ℕ+) (n : ℕ+) : R.toFunPiQ K (R.constOneQ K) n = 1 := by
  have hae := (R.memLp_constOneQ K).coeFn_toLp
  rw [R.ae_qProcessMeasure_iff_forall K] at hae; exact hae n

private lemma lp_norm_sq_qProcessMeasure (K : ℕ+) (g : Lp ℂ 2 (R.qProcessMeasure K)) :
    Summable (fun n : ℕ+ ↦ R.qProcessWeight K n * ‖R.toFunPiQ K g n‖ ^ 2) ∧
      ‖g‖ ^ 2 = ∑' n : ℕ+, R.qProcessWeight K n * ‖R.toFunPiQ K g n‖ ^ 2 :=
  lp_norm_sq_of_eq_dwmQ (R.qProcessWeight_pos K) (R.qProcessMeasure_eq_dwm K) g

/-- Norm squared identity $\|g\|_{L^2(\mathfrak{m}^{(K)})}^2 =
\sum_{n \ge 1} \mathfrak{m}^{(K)}(\{n\}) |g(n)|^2$. -/
theorem norm_sq_qProcessMeasure_eq_tsum (K : ℕ+) (g : Lp ℂ 2 (R.qProcessMeasure K)) :
    ‖g‖ ^ 2 = ∑' n : ℕ+, R.qProcessWeight K n * ‖R.toFunPiQ K g n‖ ^ 2 :=
  (R.lp_norm_sq_qProcessMeasure K g).2

/-- **Scaled unitary equivalence $L^2(\mathfrak{m}^{(K)}) \simeq_L L^2(\pi^{(K)})$** given by
$(U g)(n) = \psi_0^{(K)}(n) g(n)$ with $\|U g\|_{L^2(\pi^{(K)})}^2 =
\langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}} \|g\|_{L^2(\mathfrak{m}^{(K)})}^2$. -/
def qProcessEquivPi (K : ℕ+) : Lp ℂ 2 (R.qProcessMeasure K) ≃L[ℂ] Lp ℂ 2 (R.piMeasure K) := by
  let c : ℝ := (⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re
  have hc_pos : 0 < c := R.inner_psiVec_zero_constOnePi_pos K
  have hbase := R.weightedMeasureEquivPi K (R.qProcessWeight K)
    (fun n ↦ (R.toFunPi K (R.psiVec K 0) n).re)
    (R.qProcessWeight_pos K) (R.psiVec_zero_re_pos K) hc_pos (inv_pos.mpr hc_pos)
    (fun n ↦ le_of_eq (by
      rw [R.qProcessWeight_def, R.qsdWeight_def, div_eq_mul_inv]
      have hc_ne : c ≠ 0 := hc_pos.ne'; dsimp only [c] at hc_ne ⊢; field_simp [hc_ne]))
    (fun n ↦ le_of_eq (by rw [R.qProcessWeight_def, R.qsdWeight_def, div_eq_mul_inv]; ring))
  exact (R.qProcessMeasure_eq_dwm K).symm ▸ hbase

@[simp, grind =]
theorem toFunPi_qProcessEquivPi (K : ℕ+) (g : Lp ℂ 2 (R.qProcessMeasure K)) (n : ℕ+) :
    R.toFunPi K (R.qProcessEquivPi K g) n = R.toFunPi K (R.psiVec K 0) n * R.toFunPiQ K g n := by
  have heq : ∀ μ : Measure ℕ+, (h : R.qProcessMeasure K = μ) →
      ∀ (e : Lp ℂ 2 μ ≃L[ℂ] Lp ℂ 2 (R.piMeasure K)),
        (∀ x : Lp ℂ 2 μ, R.toFunPi K (e x) n = R.toFunPi K (R.psiVec K 0) n * (x : ℕ+ → ℂ) n) →
        R.toFunPi K ((h.symm ▸ e :
            Lp ℂ 2 (R.qProcessMeasure K) ≃L[ℂ] Lp ℂ 2 (R.piMeasure K)) g) n =
          R.toFunPi K (R.psiVec K 0) n * R.toFunPiQ K g n := by rintro _ rfl e he; exact he g
  exact heq _ (R.qProcessMeasure_eq_dwm K) _ fun x ↦ by
    rw [R.toFunPi_weightedMeasureEquivPi, ← R.psiVec_zero_eq_reQ]

@[simp, grind =]
theorem qProcessEquivPi_constOneQ (K : ℕ+) :
    R.qProcessEquivPi K (R.constOneQ K) = R.psiVec K 0 := by
  apply R.toFunPi_ext K; intro n; rw [R.toFunPi_qProcessEquivPi, R.toFunPiQ_constOneQ, mul_one]

/-- Norm scaling identity $\|U g\|_{L^2(\pi^{(K)})}^2 =
\langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}} \|g\|_{L^2(\mathfrak{m}^{(K)})}^2$. -/
theorem norm_sq_qProcessEquivPi (K : ℕ+) (g : Lp ℂ 2 (R.qProcessMeasure K)) :
    ‖R.qProcessEquivPi K g‖ ^ 2 = (⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re * ‖g‖ ^ 2 := by
  let c : ℝ := (⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re
  rw [(R.norm_sq_piMeasure_eq_tsum K (R.qProcessEquivPi K g)).2,
    R.norm_sq_qProcessMeasure_eq_tsum K g, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [R.toFunPi_qProcessEquivPi, R.psiVec_zero_eq_reQ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (R.psiVec_zero_re_pos K n).le, mul_pow,
    R.qProcessWeight_def, R.qsdWeight_def, div_eq_mul_inv]
  have hc_ne : c ≠ 0 := (R.inner_psiVec_zero_constOnePi_pos K).ne'
  dsimp only [c] at hc_ne ⊢; field_simp [hc_ne]

/-- The $Q$-process Markov semigroup $(R_t^{(K)})_{t \ge 0}$ acting on
$L^2(\mathfrak{m}^{(K)}; \mathbb{C})$ via $(R_t^{(K)} g)(n) =
e^{t \rho_0^{(K)}} \frac{(S_t^{(K)} (\psi_0^{(K)} g))(n)}{\psi_0^{(K)}(n)}$
(Section 1.4, line 432). -/
def qProcessSemigroupOp (K : ℕ+) (t : ℝ) :
    Lp ℂ 2 (R.qProcessMeasure K) →L[ℂ] Lp ℂ 2 (R.qProcessMeasure K) :=
  ((R.qProcessEquivPi K).symm.toContinuousLinearMap.comp
    ((Real.exp (t * R.rhoSeq K 0) : ℂ) • R.killedSemigroupOp K t)).comp
      (R.qProcessEquivPi K).toContinuousLinearMap

private lemma qProcessSemigroupOp_apply (K : ℕ+) (t : ℝ) (g : Lp ℂ 2 (R.qProcessMeasure K)) :
    R.qProcessSemigroupOp K t g =
      (R.qProcessEquivPi K).symm ((Real.exp (t * R.rhoSeq K 0) : ℂ) •
        R.killedSemigroupOp K t (R.qProcessEquivPi K g)) := rfl

@[simp, grind =]
theorem qProcessSemigroupOp_constOneQ (K : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    R.qProcessSemigroupOp K t (R.constOneQ K) = R.constOneQ K := by
  rw [R.qProcessSemigroupOp_apply, R.qProcessEquivPi_constOneQ,
    R.killedSemigroupOp_psiVec K ht 0, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
  have h0 : t * R.rhoSeq K 0 + -t * R.rhoSeq K 0 = 0 := by ring
  rw [h0, Real.exp_zero, Complex.ofReal_one, one_smul, ← R.qProcessEquivPi_constOneQ K,
    ContinuousLinearEquiv.symm_apply_apply]

private lemma integrable_qProcessMeasure_of_memLp2 (K : ℕ+) (g : Lp ℂ 2 (R.qProcessMeasure K)) :
    Integrable (R.toFunPiQ K g) (R.qProcessMeasure K) := by
  rw [R.qProcessMeasure_eq_dwm K, integrable_discreteWeightMeasure_iff (R.qProcessWeight_pos K)]
  refine (((R.lp_norm_sq_qProcessMeasure K g).1.add (R.summable_qProcessWeight K)).div_const
    2).of_nonneg_of_le (fun n ↦ mul_nonneg (R.qProcessWeight_pos K n).le (norm_nonneg _))
    fun n ↦ by
      have hw_nn := (R.qProcessWeight_pos K n).le
      nlinarith [sq_nonneg (‖R.toFunPiQ K g n‖ - 1)]

private lemma integral_qProcessMeasure_eq_tsum (K : ℕ+) (g : Lp ℂ 2 (R.qProcessMeasure K)) :
    ∫ n, R.toFunPiQ K g n ∂(R.qProcessMeasure K) =
      ∑' n : ℕ+, (R.qProcessWeight K n : ℂ) * R.toFunPiQ K g n := by
  have hint := R.integrable_qProcessMeasure_of_memLp2 K g
  rw [R.qProcessMeasure_eq_dwm K] at hint ⊢
  exact integral_discreteWeightMeasure_eq_tsum (R.qProcessWeight_pos K) hint

/-- **Exponential relaxation of the $Q$-process semigroup in $L^2(\mathfrak{m}^{(K)})$**
(Section 1.4, line 439): for $t \ge 0$ and $g \in L^2(\mathfrak{m}^{(K)}; \mathbb{C})$,
$\|R_t^{(K)} g - \langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}}
\bigl(\int g \,\mathrm{d}\mathfrak{m}^{(K)}\bigr) \mathbf{1}\|_{L^2(\mathfrak{m}^{(K)})}
\le e^{-t(\rho_1^{(K)} - \rho_0^{(K)})} \|g\|_{L^2(\mathfrak{m}^{(K)})}$. -/
theorem qProcess_relaxation (K : ℕ+) {t : ℝ} (ht : 0 ≤ t)
    (g : Lp ℂ 2 (R.qProcessMeasure K)) :
    ‖R.qProcessSemigroupOp K t g -
        (((⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re : ℂ) *
          ∫ n, R.toFunPiQ K g n ∂(R.qProcessMeasure K)) • R.constOneQ K‖ ≤
      Real.exp (-t * (R.rhoSeq K 1 - R.rhoSeq K 0)) * ‖g‖ := by
  let c : ℝ := (⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re
  have hc_pos : 0 < c := R.inner_psiVec_zero_constOnePi_pos K
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hinner_eq : ⟪R.psiVec K 0, R.qProcessEquivPi K g⟫_ℂ =
      (c : ℂ) * ∫ n, R.toFunPiQ K g n ∂(R.qProcessMeasure K) := by
    rw [R.integral_qProcessMeasure_eq_tsum K g, ← tsum_mul_left, R.inner_piMeasure_eq_tsum K]
    refine tsum_congr fun n ↦ ?_
    rw [R.toFunPi_qProcessEquivPi, R.qProcessWeight_def, R.qsdWeight_def, div_eq_mul_inv,
      R.psiVec_zero_conj_eq_reQ, R.psiVec_zero_eq_reQ]
    push_cast; simp only [Complex.ofReal_re]; dsimp only [c] at hc_ne ⊢; field_simp [hc_ne]
  let diff : Lp ℂ 2 (R.qProcessMeasure K) :=
    R.qProcessSemigroupOp K t g -
      ((c : ℂ) * ∫ n, R.toFunPiQ K g n ∂(R.qProcessMeasure K)) • R.constOneQ K
  have hU_diff : R.qProcessEquivPi K diff =
      (Real.exp (t * R.rhoSeq K 0) : ℂ) • R.killedSemigroupOp K t (R.qProcessEquivPi K g) -
        ⟪R.psiVec K 0, R.qProcessEquivPi K g⟫_ℂ • R.psiVec K 0 := by
    dsimp only [diff]; rw [map_sub, map_smul, R.qProcessEquivPi_constOneQ, hinner_eq,
      R.qProcessSemigroupOp_apply, ContinuousLinearEquiv.apply_symm_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hrel_sq :=
    pow_le_pow_left₀ (norm_nonneg _) (R.relaxation_to_qsd K ht (R.qProcessEquivPi K g)) 2
  rw [← hU_diff, R.norm_sq_qProcessEquivPi K diff, mul_pow, R.norm_sq_qProcessEquivPi K g]
    at hrel_sq
  have hdiv := le_of_mul_le_mul_left (show c * ‖diff‖ ^ 2 ≤
    c * (Real.exp (-t * (R.rhoSeq K 1 - R.rhoSeq K 0)) ^ 2 * ‖g‖ ^ 2) by linarith) hc_pos
  exact hdiv.trans_eq (by ring)

/-- **Repaired $Q$-process correlation decay bound** (Section 1.4, line 444): for $t \ge 0$ and
$g_1, g_2 \in L^2(\mathfrak{m}^{(K)}; \mathbb{C})$,
$\left|\int \overline{g_1}\, (R_t^{(K)} g_2)\,\mathrm{d}\mathfrak{m}^{(K)} -
\langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}}
\overline{\int g_1\,\mathrm{d}\mathfrak{m}^{(K)}}
\int g_2\,\mathrm{d}\mathfrak{m}^{(K)}\right| \le
e^{-t(\rho_1^{(K)} - \rho_0^{(K)})} \|g_1\|_{L^2(\mathfrak{m}^{(K)})}
\|g_2\|_{L^2(\mathfrak{m}^{(K)})}$. -/
theorem qProcess_correlation_decay (K : ℕ+) {t : ℝ} (ht : 0 ≤ t)
    (g₁ g₂ : Lp ℂ 2 (R.qProcessMeasure K)) :
    ‖(∫ n, starRingEnd ℂ (R.toFunPiQ K g₁ n) *
          R.toFunPiQ K (R.qProcessSemigroupOp K t g₂) n ∂(R.qProcessMeasure K)) -
        ((⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re : ℂ) *
          (starRingEnd ℂ (∫ n, R.toFunPiQ K g₁ n ∂(R.qProcessMeasure K))) *
          (∫ n, R.toFunPiQ K g₂ n ∂(R.qProcessMeasure K))‖ ≤
      Real.exp (-t * (R.rhoSeq K 1 - R.rhoSeq K 0)) * ‖g₁‖ * ‖g₂‖ := by
  let c : ℝ := (⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re
  have hc_pos : 0 < c := R.inner_psiVec_zero_constOnePi_pos K
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hint_prod : ∀ u v : Lp ℂ 2 (R.qProcessMeasure K),
      Integrable (fun n : ℕ+ ↦ starRingEnd ℂ (R.toFunPiQ K u n) * R.toFunPiQ K v n)
        (discreteWeightMeasure (R.qProcessWeight K)) := fun u v ↦ by
    rw [integrable_discreteWeightMeasure_iff (R.qProcessWeight_pos K)]
    refine (((R.lp_norm_sq_qProcessMeasure K u).1.add
      (R.lp_norm_sq_qProcessMeasure K v).1).div_const 2).of_nonneg_of_le
      (fun n ↦ mul_nonneg (R.qProcessWeight_pos K n).le (norm_nonneg _)) fun n ↦ ?_
    rw [norm_mul, starRingEnd_apply, norm_star]; have hw_nn := (R.qProcessWeight_pos K n).le
    nlinarith [sq_nonneg (‖R.toFunPiQ K u n‖ - ‖R.toFunPiQ K v n‖)]
  let m₂ : ℂ := ∫ n, R.toFunPiQ K g₂ n ∂(R.qProcessMeasure K)
  let diff : Lp ℂ 2 (R.qProcessMeasure K) :=
    R.qProcessSemigroupOp K t g₂ - ((c : ℂ) * m₂) • R.constOneQ K
  have hinner_pi : ⟪R.qProcessEquivPi K g₁, R.qProcessEquivPi K diff⟫_ℂ =
      (c : ℂ) * ((∫ n, starRingEnd ℂ (R.toFunPiQ K g₁ n) *
          R.toFunPiQ K (R.qProcessSemigroupOp K t g₂) n ∂(R.qProcessMeasure K)) -
        (c : ℂ) * (starRingEnd ℂ (∫ n, R.toFunPiQ K g₁ n ∂(R.qProcessMeasure K))) * m₂) := by
    let p₁ : ℕ+ → ℂ := fun n ↦
      starRingEnd ℂ (R.toFunPiQ K g₁ n) * R.toFunPiQ K (R.qProcessSemigroupOp K t g₂) n
    have hsum1 : Summable (fun n : ℕ+ ↦ (R.qProcessWeight K n : ℂ) * p₁ n) :=
      Summable.of_norm (((integrable_discreteWeightMeasure_iff (R.qProcessWeight_pos K) p₁).mp
        (hint_prod g₁ (R.qProcessSemigroupOp K t g₂))).congr fun n ↦ by
          simp only [p₁, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (R.qProcessWeight_pos K n).le])
    have hs1 : Summable (fun n : ℕ+ ↦ (R.qProcessWeight K n : ℂ) * R.toFunPiQ K g₁ n) := by
      have hint1 := R.integrable_qProcessMeasure_of_memLp2 K g₁
      rw [R.qProcessMeasure_eq_dwm K, integrable_discreteWeightMeasure_iff (R.qProcessWeight_pos K)]
        at hint1
      exact Summable.of_norm (hint1.congr fun n ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (R.qProcessWeight_pos K n).le])
    have hsum2 : Summable (fun n : ℕ+ ↦
        (c : ℂ) * starRingEnd ℂ ((R.qProcessWeight K n : ℂ) * R.toFunPiQ K g₁ n) * m₂) :=
      (((Complex.conjCLE.summable (f := fun n : ℕ+ ↦ (R.qProcessWeight K n : ℂ) *
        R.toFunPiQ K g₁ n)).mpr hs1).mul_left (c : ℂ)).mul_right m₂
    have hid_int1 : (∫ n, p₁ n ∂(R.qProcessMeasure K)) =
        ∑' n : ℕ+, (R.qProcessWeight K n : ℂ) * p₁ n := by
      have hint := hint_prod g₁ (R.qProcessSemigroupOp K t g₂)
      have hcast : ∀ μ : Measure ℕ+, R.qProcessMeasure K = μ → Integrable p₁ μ →
          ∫ n, p₁ n ∂(R.qProcessMeasure K) = ∫ n, p₁ n ∂μ := by rintro _ rfl _; rfl
      rw [hcast _ (R.qProcessMeasure_eq_dwm K) hint]
      exact integral_discreteWeightMeasure_eq_tsum (R.qProcessWeight_pos K) hint
    have hid_int2 : (∫ n, R.toFunPiQ K g₁ n ∂(R.qProcessMeasure K)) =
        ∑' n : ℕ+, (R.qProcessWeight K n : ℂ) * R.toFunPiQ K g₁ n :=
      R.integral_qProcessMeasure_eq_tsum K g₁
    change _ = (c : ℂ) * ((∫ n, p₁ n ∂(R.qProcessMeasure K)) - _)
    rw [R.inner_piMeasure_eq_tsum K, hid_int1, hid_int2, Complex.conj_tsum, ← tsum_mul_left,
      ← tsum_mul_right, ← hsum1.tsum_sub hsum2, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [R.toFunPi_qProcessEquivPi, R.toFunPi_qProcessEquivPi]; dsimp only [diff, p₁]
    rw [sub_eq_add_neg, ← neg_one_smul ℂ, R.toFunPiQ_add, R.toFunPiQ_smul, R.toFunPiQ_smul,
      R.toFunPiQ_constOneQ, R.qProcessWeight_def, R.qsdWeight_def, div_eq_mul_inv,
      map_mul, map_mul, Complex.conj_ofReal, R.psiVec_zero_conj_eq_reQ, R.psiVec_zero_eq_reQ]
    push_cast; simp only [Complex.ofReal_re]; dsimp only [c] at hc_ne ⊢; field_simp [hc_ne]; ring
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (R.qProcessEquivPi K g₁) (R.qProcessEquivPi K diff)
  have hn : ∀ u : Lp ℂ 2 (R.qProcessMeasure K), ‖R.qProcessEquivPi K u‖ = Real.sqrt c * ‖u‖ :=
    fun u ↦ (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
      (by rw [mul_pow, Real.sq_sqrt hc_pos.le, R.norm_sq_qProcessEquivPi K u])
  rw [hinner_pi, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
    hn g₁, hn diff] at hcs
  have hcs' : c * ‖(∫ n, starRingEnd ℂ (R.toFunPiQ K g₁ n) *
        R.toFunPiQ K (R.qProcessSemigroupOp K t g₂) n ∂(R.qProcessMeasure K)) -
      (c : ℂ) * (starRingEnd ℂ (∫ n, R.toFunPiQ K g₁ n ∂(R.qProcessMeasure K))) * m₂‖ ≤
      c * (‖g₁‖ * ‖diff‖) := by
    calc c * _ ≤ (Real.sqrt c * ‖g₁‖) * (Real.sqrt c * ‖diff‖) := hcs
      _ = (Real.sqrt c * Real.sqrt c) * (‖g₁‖ * ‖diff‖) := by ring
      _ = c * (‖g₁‖ * ‖diff‖) := by rw [Real.mul_self_sqrt hc_pos.le]
  exact (le_of_mul_le_mul_left hcs' hc_pos).trans
    ((mul_le_mul_of_nonneg_left (R.qProcess_relaxation K ht g₂) (norm_nonneg _)).trans_eq
      (by ring))

/-- **Normalized $Q$-process correlation decay bound** under the stationary probability measure
$\mathfrak{m}_{\mathrm{prob}}^{(K)} = \langle \psi_0^{(K)}, \mathbf{1} \rangle_{\pi^{(K)}}
\mathfrak{m}^{(K)}$, where the product of expectations has coefficient $1$. -/
theorem qProcessProb_correlation_decay (K : ℕ+) {t : ℝ} (ht : 0 ≤ t)
    (g₁ g₂ : Lp ℂ 2 (R.qProcessMeasure K)) :
    ‖(∫ n, starRingEnd ℂ (R.toFunPiQ K g₁ n) *
          R.toFunPiQ K (R.qProcessSemigroupOp K t g₂) n ∂(R.qProcessProbMeasure K)) -
        (starRingEnd ℂ (∫ n, R.toFunPiQ K g₁ n ∂(R.qProcessProbMeasure K))) *
          (∫ n, R.toFunPiQ K g₂ n ∂(R.qProcessProbMeasure K))‖ ≤
      ((⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re) *
        Real.exp (-t * (R.rhoSeq K 1 - R.rhoSeq K 0)) * ‖g₁‖ * ‖g₂‖ := by
  let c : ℝ := (⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re
  have hc_pos : 0 < c := R.inner_psiVec_zero_constOnePi_pos K
  have hprob : R.qProcessProbMeasure K = ENNReal.ofReal c • R.qProcessMeasure K := by
    ext s hs
    rw [R.qProcessProbMeasure_def K, smul_apply, R.qProcessMeasure_def K,
      Measure.sum_apply _ hs, Measure.sum_apply _ hs, smul_eq_mul, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul hc_pos.le]
    congr 2; rw [R.qProcessProbWeight_def, R.qProcessWeight_def, R.qsdWeight_def, div_eq_mul_inv]
    have hc_ne : c ≠ 0 := hc_pos.ne'; dsimp only [c] at hc_ne ⊢; field_simp [hc_ne]
  have halg : ∀ a b d e : ℂ, a * b - (a * d) * (a * e) = a * (b - a * d * e) :=
    fun _ _ _ _ ↦ by ring
  rw [hprob, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hc_pos.le, Complex.real_smul, Complex.real_smul, Complex.real_smul,
    map_mul, Complex.conj_ofReal, halg, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hc_pos.le]
  exact (mul_le_mul_of_nonneg_left (R.qProcess_correlation_decay K ht g₁ g₂) hc_pos.le).trans_eq
    (by ring)

end QProcess

end BirthDeathRates

/-! ### 2. Counterexample to the Unnormalized Line-444 Correlation Formula -/

section Counterexample

/-- **Counterexample to the unnormalized $Q$-process correlation inequality (Section 1.4,
lines 444–446 of arXiv:2204.10748v1)**: for the logistic model $b(x) = 2x$, $d(x) = x(1 + x)$
(`logisticRates` with $\mu = 1, \lambda = 2$), $K = 1$, and $g_1 = g_2 = \mathbf{1} \in
L^2(\mathfrak{m}^{(1)})$, we have $\langle \psi_0^{(1)}, \mathbf{1} \rangle_{\pi^{(1)}} \in
(0, 1)$, so the left-hand side of the literal formula without the normalization factor
$\langle \psi_0^{(1)}, \mathbf{1} \rangle_{\pi^{(1)}}$ is a strictly positive constant while
the right-hand side decays exponentially to $0$ as $t \to \infty$. -/
theorem logisticRates_qProcess_literal_line444_counterexample :
    ∃ (R : BirthDeathRates) (K : ℕ+) (g₁ g₂ : Lp ℂ 2 (R.qProcessMeasure K)) (t : ℝ),
      0 < t ∧
        Real.exp (-t * (R.rhoSeq K 1 - R.rhoSeq K 0)) * ‖g₁‖ * ‖g₂‖ <
          ‖(∫ n, starRingEnd ℂ (R.toFunPiQ K g₁ n) *
                R.toFunPiQ K (R.qProcessSemigroupOp K t g₂) n ∂(R.qProcessMeasure K)) -
              (starRingEnd ℂ (∫ n, R.toFunPiQ K g₁ n ∂(R.qProcessMeasure K))) *
                (∫ n, R.toFunPiQ K g₂ n ∂(R.qProcessMeasure K))‖ := by
  let R : BirthDeathRates :=
    logisticRates (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
  refine ⟨R, 1, R.constOneQ 1, R.constOneQ 1, ?_⟩
  let c : ℝ := (⟪R.psiVec 1 0, R.constOnePi 1⟫_ℂ).re
  have hc_pos : 0 < c := R.inner_psiVec_zero_constOnePi_pos 1
  have hpi1 : R.piWeight 1 1 = 1 / 2 := by
    rw [R.piWeight_one, R.muRate_def]; dsimp only [R]; rw [logisticRates_d]; norm_num
  have hrat : ∀ n : ℕ+, R.lambdaRate 1 n / R.muRate 1 (n + 1) ≤ 1 / 2 := fun n ↦ by
    rw [R.lambdaRate_def, R.muRate_def]; dsimp only [R]; rw [logisticRates_b, logisticRates_d]
    have hn : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
    simp only [PNat.val_ofNat, Nat.cast_one, div_one, PNat.add_coe, Nat.cast_add]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hpi_tail : ∀ k : ℕ, R.piWeight 1 (pnatOfNatQ (k + 1)) ≤ (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ k :=
    fun k ↦ by
    induction k with
    | zero =>
      have hp : pnatOfNatQ 1 = (1 : ℕ+) + 1 := rfl
      rw [pow_zero, mul_one, hp, R.piWeight_succ, hpi1, R.lambdaRate_def, R.muRate_def]
      dsimp only [R]; rw [logisticRates_b, logisticRates_d]; norm_num
    | succ k ih =>
      have hp : pnatOfNatQ (k + 1 + 1) = pnatOfNatQ (k + 1) + 1 := rfl
      rw [hp, R.piWeight_succ, mul_div_assoc]
      exact (mul_le_mul ih (hrat _) (div_nonneg (R.lambdaRate_pos _ _).le (R.muRate_pos _ _).le)
        (by positivity)).trans_eq (by rw [pow_succ]; ring)
  have hsum_pi_lt : ∑' n : ℕ+, R.piWeight 1 n ≤ 5 / 6 := by
    rw [tsum_pnat_eq_tsum_natQ,
      ← (summable_pnat_iff_natQ.mp (R.summable_piWeight 1)).sum_add_tsum_nat_add 1,
      Finset.sum_range_one]
    have h0 : pnatOfNatQ 0 = 1 := rfl; rw [h0, hpi1]
    have htsum_tail : (∑' k : ℕ, R.piWeight 1 (pnatOfNatQ (k + 1))) ≤ 1 / 3 :=
      (((summable_nat_add_iff 1).mpr
        (summable_pnat_iff_natQ.mp (R.summable_piWeight 1))).tsum_le_tsum hpi_tail
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)).trans_eq
        (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
    linarith
  have hc_lt_one : c < 1 := by
    have hcs := (Complex.abs_re_le_norm (⟪R.psiVec 1 0, R.constOnePi 1⟫_ℂ)).trans
      (norm_inner_le_norm _ _)
    have hpsi_norm : ‖R.psiVec 1 0‖ = 1 := by
      rw [← R.psiBasis_apply 1 0]; exact (R.psiBasis 1).orthonormal.norm_eq_one 0
    have hone_sq : ‖R.constOnePi 1‖ ^ 2 < 1 ^ 2 := by
      rw [(R.norm_sq_piMeasure_eq_tsum 1 (R.constOnePi 1)).2]
      calc ∑' n : ℕ+, R.piWeight 1 n * ‖R.toFunPi 1 (R.constOnePi 1) n‖ ^ 2
          = ∑' n : ℕ+, R.piWeight 1 n := tsum_congr fun n ↦ by simp
        _ ≤ 5 / 6 := hsum_pi_lt
        _ < 1 ^ 2 := by norm_num
    have hone_lt : ‖R.constOnePi 1‖ < 1 := by nlinarith [norm_nonneg (R.constOnePi 1)]
    rw [hpsi_norm, one_mul] at hcs
    have habs : c ≤ |c| := le_abs_self c; dsimp only [c] at habs ⊢; linarith
  have hint_const : ∫ n, R.toFunPiQ 1 (R.constOneQ 1) n ∂(R.qProcessMeasure 1) = (c⁻¹ : ℂ) := by
    rw [R.integral_qProcessMeasure_eq_tsum 1]
    simp only [R.toFunPiQ_constOneQ, mul_one, ← Complex.ofReal_tsum, R.tsum_qProcessWeight 1]
    push_cast; rfl
  have h1_lt : 1 < c⁻¹ := (one_lt_inv₀ hc_pos).mpr hc_lt_one
  have hnorm_q : ‖R.constOneQ 1‖ ^ 2 = c⁻¹ := by
    rw [R.norm_sq_qProcessMeasure_eq_tsum 1 (R.constOneQ 1)]
    simp only [R.toFunPiQ_constOneQ, norm_one, one_pow, mul_one, R.tsum_qProcessWeight 1]; rfl
  have hgap : 0 < R.rhoSeq 1 1 - R.rhoSeq 1 0 :=
    sub_pos.mpr (R.rhoSeq_strictMono 1 Nat.zero_lt_one)
  let t₀ : ℝ := max 1 ((Real.log (2 / (c⁻¹ - 1))) / (R.rhoSeq 1 1 - R.rhoSeq 1 0))
  refine ⟨t₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  rw [R.qProcessSemigroupOp_constOneQ 1 (zero_le_one.trans (le_max_left _ _)),
    show (fun n : ℕ+ ↦ starRingEnd ℂ (R.toFunPiQ 1 (R.constOneQ 1) n) *
      R.toFunPiQ 1 (R.constOneQ 1) n) = fun n ↦ R.toFunPiQ 1 (R.constOneQ 1) n from
      funext fun n ↦ by simp,
    hint_const, map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (by nlinarith [inv_pos.mpr hc_pos]), mul_assoc, ← sq, hnorm_q]
  have hexp_le : Real.exp (-t₀ * (R.rhoSeq 1 1 - R.rhoSeq 1 0)) ≤ (c⁻¹ - 1) / 2 := by
    have hmul_ge := (div_le_iff₀ hgap).mp (le_max_right 1
      ((Real.log (2 / (c⁻¹ - 1))) / (R.rhoSeq 1 1 - R.rhoSeq 1 0)))
    calc Real.exp (-t₀ * (R.rhoSeq 1 1 - R.rhoSeq 1 0))
        ≤ Real.exp (-Real.log (2 / (c⁻¹ - 1))) := Real.exp_le_exp.mpr (by linarith)
      _ = (c⁻¹ - 1) / 2 := by
          rw [Real.exp_neg, Real.exp_log (div_pos two_pos (sub_pos.mpr h1_lt)), inv_div]
  nlinarith [inv_pos.mpr hc_pos]

end Counterexample

end Papers.arxiv_2204_10748

end
