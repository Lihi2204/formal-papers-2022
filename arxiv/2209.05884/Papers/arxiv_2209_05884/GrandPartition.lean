module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Francesco Fidaleo, "On the
   Thermodynamics of the q-Particles", arXiv:2209.05884 (v1), https://arxiv.org/abs/2209.05884v1,
   DOI: https://doi.org/10.3390/e24020159. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2209_05884.FullFockOneMode

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Multi-Mode Quon Grand Partition Function, Bounds, Uniform Limit, and Landau Potential

Formalizes Section 4 (`\label{gpfqmm}`, `main.tex:621-756`) of Fabio Ciolli and Francesco Fidaleo,
*On the Thermodynamics of the q-Particles*, `arXiv:2209.05884v1`:

1. **Theorem 4.1 — Sharp repair and disproof**: proves the sharp repaired bounds
   $Z_q(\beta, z) \le \exp(z \zeta(\beta))$ for $q \le 0$ (`grandPartition_le_fermi`) and
   $Z_q(\beta, z) \le \exp(z \zeta(\beta) / (1 - z q e^{-\beta \min \sigma(H)}))$ for $q > 0$
   (`grandPartition_le_bose`), and refutes the literal `main.tex:655` inequality carrying a
   spurious factor of $q$ in the numerator (`thm4_1_paper_bound_false`,
   `not_forall_thm4_1_paper_bound`).
2. **Proposition 4.2**: differentiates $\ln Z_q$ with respect to an isolated
   eigenvalue $\varepsilon_0 \in \sigma(H)$, proving
   $-\beta^{-1} \partial_{\varepsilon_0} \ln Z_q = n_q(\varepsilon_0)$
   (`hasDerivAt_log_grandPartition_perturbEigenvalue`,
   `neg_inv_beta_mul_deriv_log_grandPartition_eq_occNum`).
3. **Proposition 4.3 (`main.tex:708-723`)**: proves uniform convergence $Z_q(\beta, z) \to
   Z_0(\beta, z)$ as $q \to 0$ on strips $[\beta_0, \infty) \times [0, \delta]$ with $\beta_0 > 0$
   and $\delta < e^{\beta_0 \min \sigma(H)}$ (`abs_log_grandPartition_sub_boltzmann_le`,
   `tendstoUniformlyOn_grandPartition_zero`).
4. **Landau Potential (`\label{granpot}`, `\eqref{pivu0}`, `\eqref{pivu}`)**:
   establishes the Boltzmann ideal gas law (`boltzmann_ideal_gas_law`), fugacity derivatives of
   $\ln Z_q$ and $\Omega_q$ (`hasDerivAt_log_grandPartition_fugacity`,
   `hasDerivAt_landauPotential_fugacity`), the repaired identity
   $N = -\beta z \partial_z \Omega_q = z \partial_z \ln Z_q$
   (`totalNum_eq_neg_beta_mul_z_deriv_landauPotential`), and refutes literal `\eqref{pivu}`
   missing the $\beta$ factor (`eq_pivu_paper_false`, `not_forall_eq_pivu_paper`).

## Main declarations

* `grandPartition_le_fermi`, `grandPartition_le_bose`, `thm4_1_paper_bound_false`,
  `not_forall_thm4_1_paper_bound`: repaired Theorem 4.1 and counterexample on
  $\ell^2(\mathbb{N}, \mathbb{C})$.
* `hasDerivAt_log_grandPartition_perturbEigenvalue`,
  `neg_inv_beta_mul_deriv_log_grandPartition_eq_occNum`: Proposition 4.2.
* `validQuonRegion_on_strip`, `isGibbsTraceClass_on_strip`,
  `abs_log_grandPartition_sub_boltzmann_le`, `tendstoUniformlyOn_grandPartition_zero`:
  Proposition 4.3 uniform limit as $q \to 0$.
* `landauPotential_zero`, `neg_landauPotential_ne_zero`, `boltzmann_ideal_gas_law`,
  `hasDerivAt_log_grandPartition_fugacity`, `hasDerivAt_landauPotential_fugacity`,
  `totalNum_eq_neg_beta_mul_z_deriv_landauPotential`, `eq_pivu_paper_false`,
  `not_forall_eq_pivu_paper`: Landau grand potential and `\eqref{pivu}` repair and disproof.

## Source correspondence

Corresponds to Section 4 (`\label{gpfqmm}`, `main.tex:621-756`) of `arXiv:2209.05884v1`:
* `main.tex:649-663`: `grandPartition_le_fermi`, `grandPartition_le_bose`,
  `thm4_1_paper_bound_false`, `not_forall_thm4_1_paper_bound`.
* `main.tex:666-704`: `hasDerivAt_log_grandPartition_perturbEigenvalue`,
  `neg_inv_beta_mul_deriv_log_grandPartition_eq_occNum`.
* `main.tex:708-723` (Proposition 4.3): `validQuonRegion_on_strip`, `isGibbsTraceClass_on_strip`,
  `abs_log_grandPartition_sub_boltzmann_le`, `tendstoUniformlyOn_grandPartition_zero`.
* `main.tex:724-754` (`\label{granpot}`, `\eqref{pivu0}`, `\eqref{pivu}`): `landauPotential_zero`,
  `neg_landauPotential_ne_zero`, `boltzmann_ideal_gas_law`,
  `hasDerivAt_log_grandPartition_fugacity`, `hasDerivAt_landauPotential_fugacity`,
  `totalNum_eq_neg_beta_mul_z_deriv_landauPotential`, `eq_pivu_paper_false`,
  `not_forall_eq_pivu_paper`.

## Formalization Notes

* **Erratum #1 (`main.tex:655`, Theorem 4.1 / `\label{Qgp}`)**: for $q \in (0, 1]$, substituting
  Proposition 2.1 (`grandPartitionBose_le`) into $Z_q(z) = (Z_1(z q))^{1/q}$ cancels the numerator
  factor $q$, giving $\exp(z \zeta(\beta) / (1 - z q e^{-\beta \min \sigma(H)}))$ rather than
  $\exp(\zeta(\beta) z q / (1 - z q e^{-\beta \min \sigma(H)}))$. The literal bound fails on
  $\ell^2(\mathbb{N}, \mathbb{C})$ with $H = \mathrm{diag}(n)$ at $(q, \beta, z) = (1/2, 1, 1/2)$
  (`thm4_1_paper_bound_false`).
* **Erratum #2 (`main.tex:742-751`, `\eqref{pivu}`)**: since $\Omega_q = -\beta^{-1} \ln Z_q$,
  the particle number identity is $N = -\beta z \partial_z \Omega_q = z \partial_z \ln Z_q$
  (`totalNum_eq_neg_beta_mul_z_deriv_landauPotential`), whereas literal `\eqref{pivu}` writes
  $N = -z \partial_z \Omega_q$, missing the factor $\beta = (k_B T)^{-1}$ whenever $\beta \ne 1$
  (`eq_pivu_paper_false`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology InnerProductSpace
open scoped LinearPMap ENNReal lp

namespace Papers.arxiv_2209_05884

/-! ### Part 1: Infinite-Dimensional Witness on `ℓ²(ℕ, ℂ)` and Shared Trace Helpers -/

section NatSeqWitness

/-- `ℓ²(ℕ, ℂ)` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_l2_nat : ¬ FiniteDimensional ℂ ℓ²(ℕ, ℂ) := by
  intro hfin
  have _ : Finite ℕ :=
    (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)).orthonormal.linearIndependent.finite
  exact not_finite ℕ

/-- `ℓ²(ℕ, ℂ)` is nontrivial. -/
theorem nontrivial_l2_nat : Nontrivial ℓ²(ℕ, ℂ) := by
  refine ⟨⟨lp.single 2 0 (1 : ℂ), 0, ?_⟩⟩
  intro h
  have h0 := congrArg (fun x : ℓ²(ℕ, ℂ) => x 0) h
  simp at h0

/-- `ℓ²(ℕ, ℂ)` is separable. -/
theorem separableSpace_l2_nat : TopologicalSpace.SeparableSpace ℓ²(ℕ, ℂ) :=
  lp.separableSpace (E := fun _ : ℕ => ℂ) (p := 2) (by norm_num)

private lemma natSeqOp_natCast_basis_eigen (n : ℕ) :
    ∃ hk : (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) n ∈
        (natSeqOp (fun k : ℕ => (k : ℝ))).domain,
      (natSeqOp (fun k : ℕ => (k : ℝ)))
        ⟨(default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) n, hk⟩ =
        ((n : ℝ) : ℂ) • (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) n := by
  rw [natSeqOp_def]
  exact diagPMap_eigenbasis (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ))
    (fun k : ℕ => (k : ℝ)) n

/-- `natSeqOp Nat.cast` is nonnegative. -/
theorem natSeqOp_natCast_isNonnegative :
    (natSeqOp (fun n : ℕ => (n : ℝ))).IsNonnegative :=
  isNonnegative_natSeqOp Nat.cast_nonneg

/-- `natSeqOp Nat.cast` has compact resolvent. -/
theorem natSeqOp_natCast_hasCompactResolvent :
    (natSeqOp (fun n : ℕ => (n : ℝ))).HasCompactResolvent :=
  hasCompactResolvent_natSeqOp tendsto_natCast_atTop_atTop

/-- `minSpectrum (natSeqOp Nat.cast) = 0`. -/
theorem minSpectrum_natSeqOp_natCast :
    minSpectrum (natSeqOp (fun n : ℕ => (n : ℝ))) = 0 := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)) cofinite atTop :=
    Nat.cofinite_eq_atTop ▸ tendsto_natCast_atTop_atTop
  have hspec := (spectrum_eq_ofReal_range_eigenvalues
    (isSelfAdjoint_natSeqOp _) (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ))
    hlim natSeqOp_natCast_basis_eigen).2
  rw [minSpectrum_def, hspec]
  refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨0, by simp⟩) (le_csInf ⟨0, ⟨0, by simp⟩⟩ ?_)
  · rintro r ⟨n, rfl⟩
    exact Nat.cast_nonneg n
  · rintro r ⟨n, rfl⟩
    exact Nat.cast_nonneg n

/-- For every `β > 0`, `natSeqOp Nat.cast` satisfies `IsGibbsTraceClass`. -/
theorem isGibbsTraceClass_natSeqOp_natCast {β : ℝ} (hβ : 0 < β) :
    IsGibbsTraceClass (natSeqOp (fun n : ℕ => (n : ℝ)))
      (isSelfAdjoint_natSeqOp (fun n : ℕ => (n : ℝ))) β := by
  rw [isGibbsTraceClass_iff_summable (isSelfAdjoint_natSeqOp _)
    (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) natSeqOp_natCast_basis_eigen
    (fun n => by rw [minSpectrum_natSeqOp_natCast]; exact Nat.cast_nonneg n) hβ.le]
  have hsum : Summable (fun n : ℕ => (Real.exp (-β)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ))
  refine hsum.congr fun n => ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private lemma neg_log_one_sub_div_nonneg {m q β z r : ℝ} (hq : q ≠ 0)
    (hv : ValidQuonRegion m q β z) (hm : m ≤ r) :
    0 ≤ -(Real.log (1 - z * q * Real.exp (-β * r))) / q := by
  have hexp_le : Real.exp (-β * r) ≤ Real.exp (-β * m) := by
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr hv.1)
  rcases lt_or_gt_of_ne hq with hqn | hqp
  · have h1 : 1 ≤ 1 - z * q * Real.exp (-β * r) := by
      have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hv.2.1 hqn.le)
        (Real.exp_pos (-β * r)).le
      linarith
    have hlog := Real.log_nonneg h1
    rw [neg_div, neg_nonneg]
    exact div_nonpos_of_nonneg_of_nonpos hlog hqn.le
  · have hr : z * q * Real.exp (-β * m) < 1 := hv.2.2.resolve_left (not_le_of_gt hqp)
    have hmul : z * q * Real.exp (-β * r) ≤ z * q * Real.exp (-β * m) :=
      mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hv.2.1 hqp.le)
    have hpos : 0 < 1 - z * q * Real.exp (-β * r) := by linarith
    have hle1 : 1 - z * q * Real.exp (-β * r) ≤ 1 := by
      have := mul_nonneg (mul_nonneg hv.2.1 hqp.le) (Real.exp_pos (-β * r)).le
      linarith
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)) hqp.le

private lemma summable_neg_log_one_sub_div {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hmin : ∀ k, minSpectrum H ≤ lam k) {q β z : ℝ} (hq : q ≠ 0)
    (hv : ValidQuonRegion (minSpectrum H) q β z) (htc : IsGibbsTraceClass H hH β) :
    Summable (fun k : κ => -(Real.log (1 - z * q * Real.exp (-β * lam k))) / q) := by
  have hmem := neg_inv_smul_logOneSubOp_mem_traceClass H hH hq hv htc
  refine (ContinuousLinearMap.summable_re_inner_of_mem_traceClass hmem b).congr fun k => ?_
  rw [smul_apply, logOneSubOp_eigenbasis hH b hev hmin hv k, smul_smul, inner_smul_right,
    inner_self_eq_norm_sq_to_K, b.orthonormal.1 k, RCLike.re_to_complex, ← Complex.ofReal_mul]
  simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one, Complex.ofReal_re]
  ring

end NatSeqWitness

/-! ### Part 2: Theorem 4.1 (`\label{Qgp}`, `main.tex:649-663`) — Repair and Disproof -/

section Theorem41

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- **Theorem 4.1 (`\label{Qgp}`, Fermi-like case, `main.tex:654`)**:
for all $q \le 0$ (in particular $q \in [-1, 0]$), $\beta \ge 0$, and $z \ge 0$,
$Z_q(\beta, z) \le \exp(z \zeta(\beta))$. -/
theorem grandPartition_le_fermi {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {q β z : ℝ} (hq : q ≤ 0) (hβ : 0 ≤ β) (hz : 0 ≤ z)
    (htc : IsGibbsTraceClass H hH β) :
    grandPartition H hH q β z ≤ Real.exp (z * partitionFunc H hH β) := by
  rcases eq_or_lt_of_le hq with rfl | hqn
  · rw [grandPartition_zero, grandPartitionBoltzmann_def]
  · rw [grandPartition_eq_fermi_rescale H hH hqn]
    have hnq : 0 < -q := neg_pos.mpr hqn
    have hfermi := grandPartitionFermi_le hH hβ (mul_nonneg hz hnq.le) htc
    have hpos : 0 ≤ grandPartitionFermi H hH β (z * (-q)) := by
      rw [grandPartitionFermi_def]
      exact (Real.exp_pos _).le
    have hpow := Real.rpow_le_rpow hpos hfermi (inv_pos.mpr hnq).le
    refine hpow.trans_eq ?_
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    field_simp [hqn.ne]

/-- **Theorem 4.1 (`\label{Qgp}`, sharp repaired Bose-like case, `main.tex:655`)**:
for all $q > 0$ (in particular $q \in (0, 1]$), $\beta \ge 0$, and
$0 \le z < e^{\beta \min \sigma(H)} / q$,
$Z_q(\beta, z) \le \exp\!\left(\frac{z \zeta(\beta)}{1 - z q e^{-\beta \min \sigma(H)}}\right)$,
correcting the spurious extra factor $q$ in the numerator of `main.tex:655`. -/
theorem grandPartition_le_bose {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {q β z : ℝ} (hq : 0 < q) (hβ : 0 ≤ β) (hz : 0 ≤ z)
    (hr : z * q * Real.exp (-β * minSpectrum H) < 1)
    (htc : IsGibbsTraceClass H hH β) :
    grandPartition H hH q β z ≤
      Real.exp (z * partitionFunc H hH β / (1 - z * q * Real.exp (-β * minSpectrum H))) := by
  rw [grandPartition_eq_bose_rescale H hH hq]
  have hbose := grandPartitionBose_le hH hβ (mul_nonneg hz hq.le) hr htc
  have hpos : 0 ≤ grandPartitionBose H hH β (z * q) := by
    rw [grandPartitionBose_def]
    exact (Real.exp_pos _).le
  have hpow := Real.rpow_le_rpow hpos hbose (inv_pos.mpr hq).le
  refine hpow.trans_eq ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  field_simp [hq.ne']

/-- **Disproof of literal Theorem 4.1 (`\label{Qgp}`, `main.tex:655`, Erratum #1)**:
on the separable infinite-dimensional Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$ with
$H = \mathrm{diag}(n)$ at $q = 1/2 \in (0, 1]$, $\beta = 1 > 0$,
$z = 1/2 < e^{\beta \min \sigma(H)} / q = 2$, the literal `main.tex:655` bound
$Z_q \le \exp\!\left(\frac{\zeta z q}{1 - z q e^{-\beta \min \sigma(H)}}\right)$ fails. -/
theorem thm4_1_paper_bound_false :
    let H := natSeqOp (fun n : ℕ => (n : ℝ))
    let hH := isSelfAdjoint_natSeqOp (fun n : ℕ => (n : ℝ))
    ¬ (grandPartition H hH (1 / 2) 1 (1 / 2) ≤
      Real.exp (partitionFunc H hH 1 * (1 / 2) * (1 / 2) /
        (1 - (1 / 2) * (1 / 2) * Real.exp (-1 * minSpectrum H)))) := by
  intro H hH
  have hmin_eq : minSpectrum H = 0 := minSpectrum_natSeqOp_natCast
  have htc : IsGibbsTraceClass H hH 1 := isGibbsTraceClass_natSeqOp_natCast zero_lt_one
  have hv : ValidQuonRegion (minSpectrum H) (1 / 2) 1 (1 / 2) := by
    refine ⟨zero_le_one, by norm_num, Or.inr ?_⟩
    rw [hmin_eq]
    norm_num
  have hbd : IsSpectralBddBelow H :=
    isSpectralBddBelow_of_isNonnegative hH natSeqOp_natCast_isNonnegative
  have hcr : H.HasCompactResolvent := natSeqOp_natCast_hasCompactResolvent
  have hnt : Nontrivial ℓ²(ℕ, ℂ) := nontrivial_l2_nat
  have hζ_pos : 0 < partitionFunc H hH 1 :=
    partitionFunc_pos hH hbd hcr zero_le_one htc
  let b := (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ))
  have hmin : ∀ n : ℕ, minSpectrum H ≤ (n : ℝ) := fun n => by
    rw [hmin_eq]
    exact Nat.cast_nonneg n
  have hsum_exp : Summable (fun n : ℕ => Real.exp (-1 * (n : ℝ))) :=
    (isGibbsTraceClass_iff_summable hH b natSeqOp_natCast_basis_eigen hmin zero_le_one).mp htc
  have hsum_log :
      Summable (fun n : ℕ => -(Real.log (1 - (1 / 2) * (1 / 2) * Real.exp (-1 * (n : ℝ)))) /
        (1 / 2)) :=
    summable_neg_log_one_sub_div hH b natSeqOp_natCast_basis_eigen hmin (by norm_num) hv htc
  have hterm_le : ∀ n : ℕ,
      (1 / 2 : ℝ) * Real.exp (-1 * (n : ℝ)) ≤
        -(Real.log (1 - (1 / 2) * (1 / 2) * Real.exp (-1 * (n : ℝ)))) / (1 / 2) := by
    intro n
    have hexp_le : Real.exp (-1 * (n : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
    have hu_pos : 0 < 1 - (1 / 2 : ℝ) * (1 / 2) * Real.exp (-1 * (n : ℝ)) := by
      nlinarith [Real.exp_pos (-1 * (n : ℝ))]
    have hlog := Real.log_le_sub_one_of_pos hu_pos
    have hneg : (1 / 2 : ℝ) * (1 / 2) * Real.exp (-1 * (n : ℝ)) ≤
        -Real.log (1 - (1 / 2) * (1 / 2) * Real.exp (-1 * (n : ℝ))) := by linarith
    have hdiv : ((1 / 2 : ℝ) * (1 / 2) * Real.exp (-1 * (n : ℝ))) / (1 / 2) ≤
        -(Real.log (1 - (1 / 2) * (1 / 2) * Real.exp (-1 * (n : ℝ)))) / (1 / 2) :=
      div_le_div_of_nonneg_right hneg (by norm_num)
    refine hdiv.trans_eq' ?_
    ring
  have hlog_ge :
      (1 / 2 : ℝ) * partitionFunc H hH 1 ≤ Real.log (grandPartition H hH (1 / 2) 1 (1 / 2)) := by
    rw [partitionFunc_eq_tsum hH b natSeqOp_natCast_basis_eigen hmin zero_le_one,
      log_grandPartition_eq_tsum hH b natSeqOp_natCast_basis_eigen hmin hv,
      ite_eq_right (by norm_num : (1 / 2 : ℝ) ≠ 0), ← hsum_exp.tsum_mul_left]
    exact (hsum_exp.mul_left (1 / 2)).tsum_le_tsum hterm_le hsum_log
  have hrhs_eq :
      partitionFunc H hH 1 * (1 / 2) * (1 / 2) /
          (1 - (1 / 2) * (1 / 2) * Real.exp (-1 * minSpectrum H)) =
        (1 / 3 : ℝ) * partitionFunc H hH 1 := by
    rw [hmin_eq]
    norm_num
    ring
  intro hle
  have hlog_le : Real.log (grandPartition H hH (1 / 2) 1 (1 / 2)) ≤
      partitionFunc H hH 1 * (1 / 2) * (1 / 2) /
        (1 - (1 / 2) * (1 / 2) * Real.exp (-1 * minSpectrum H)) := by
    rw [← Real.exp_le_exp, Real.exp_log (grandPartition_pos H hH (1 / 2) 1 (1 / 2))]
    exact hle
  rw [hrhs_eq] at hlog_le
  linarith

/-- Universal negation of literal Theorem 4.1 (`\label{Qgp}`, `main.tex:655`) over all
separable infinite-dimensional complex Hilbert spaces. -/
theorem not_forall_thm4_1_paper_bound :
    ¬ ∀ (ℋ : Type) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
        [TopologicalSpace.SeparableSpace ℋ] (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H),
        ¬ FiniteDimensional ℂ ℋ → H.IsNonnegative → H.HasCompactResolvent →
          ∀ q ∈ Set.Ioc (0 : ℝ) 1, ∀ β > 0, IsGibbsTraceClass H hH β →
            ∀ z ∈ Set.Ioo (0 : ℝ) (Real.exp (β * minSpectrum H) / q),
              grandPartition H hH q β z ≤
                Real.exp (partitionFunc H hH β * z * q /
                  (1 - z * q * Real.exp (-β * minSpectrum H))) := by
  intro hall
  have hsep : TopologicalSpace.SeparableSpace ℓ²(ℕ, ℂ) := separableSpace_l2_nat
  have hz_mem : (1 / 2 : ℝ) ∈
      Set.Ioo (0 : ℝ)
        (Real.exp (1 * minSpectrum (natSeqOp (fun n : ℕ => (n : ℝ)))) / (1 / 2)) := by
    rw [minSpectrum_natSeqOp_natCast]
    norm_num
  exact thm4_1_paper_bound_false
    (hall ℓ²(ℕ, ℂ) (natSeqOp (fun n : ℕ => (n : ℝ))) (isSelfAdjoint_natSeqOp _)
      not_finiteDimensional_l2_nat natSeqOp_natCast_isNonnegative
      natSeqOp_natCast_hasCompactResolvent (1 / 2) ⟨by norm_num, by norm_num⟩ 1 zero_lt_one
      (isGibbsTraceClass_natSeqOp_natCast zero_lt_one) (1 / 2) hz_mem)

end Theorem41

/-! ### Part 3: Proposition 4.2 (`\label{PropN}`, `main.tex:666-704`) -/

section Proposition42

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

private lemma min_le_minSpectrum_perturbEigenvalue {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ realSpectrum H) (x : ℝ) :
    min (minSpectrum H) x ≤ minSpectrum (perturbEigenvalue H hH ε₀ x) := by
  obtain ⟨κ, b, lam, -, hlam_ge, hlim, hev⟩ :=
    exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
  have hQ_sa := isSelfAdjoint_perturbEigenvalue hH ε₀ x
  have hQ_ev := perturbEigenvalue_eigenbasis hH b hev ε₀ x
  let lam' : κ → ℝ := fun k => if lam k = ε₀ then x else lam k
  have hlim' : Tendsto lam' cofinite atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    refine (Filter.tendsto_atTop.mp hlim (max R (|ε₀| + 1))).mono fun k hk => ?_
    have hne : lam k ≠ ε₀ := by
      have h1 : |ε₀| + 1 ≤ lam k := (le_max_right R _).trans hk
      linarith [le_abs_self ε₀]
    dsimp [lam']
    rw [ite_eq_right hne]
    exact (le_max_left R _).trans hk
  have hspec := (spectrum_eq_ofReal_range_eigenvalues hH b hlim hev).2
  have hspec' := (spectrum_eq_ofReal_range_eigenvalues hQ_sa b hlim' hQ_ev).2
  rw [hspec] at hε₀
  obtain ⟨k₀, hk₀⟩ := hε₀
  have hx_mem : x ∈ realSpectrum (perturbEigenvalue H hH ε₀ x) := by
    rw [hspec']
    refine ⟨k₀, ?_⟩
    dsimp [lam']
    rw [ite_eq_left hk₀]
  rw [minSpectrum_def]
  refine le_csInf ⟨x, hx_mem⟩ fun r hr => ?_
  rw [hspec'] at hr
  obtain ⟨k, rfl⟩ := hr
  dsimp [lam']
  split_ifs
  · exact min_le_right _ _
  · exact (min_le_left _ _).trans (hlam_ge k)

private lemma log_grandPartition_perturbEigenvalue_split_near {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {ε₀ q β z : ℝ} (hε₀ : ε₀ ∈ realSpectrum H) (hq : q ≠ 0) (hβ : 0 ≤ β) (hz : 0 ≤ z)
    (hv : ValidQuonRegion (minSpectrum H) q β z) (htc : IsGibbsTraceClass H hH β) :
    ∃ (U : Set ℝ) (C : ℝ), IsOpen U ∧ ε₀ ∈ U ∧ ∀ x ∈ U,
      Real.log (grandPartition (perturbEigenvalue H hH ε₀ x)
          (isSelfAdjoint_perturbEigenvalue hH ε₀ x) q β z) =
        (multiplicity H hH ε₀ : ℝ) *
          (-(Real.log (1 - z * q * Real.exp (-β * x))) / q) + C := by
  classical
  obtain ⟨κ, b, lam, -, hlam_ge, hlim, hev⟩ :=
    exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
  set s : Finset κ := (finite_eigenbasis_le hlim ε₀).toFinset.filter (fun k => lam k = ε₀)
  have hmult : multiplicity H hH ε₀ = s.card :=
    (spectralProj_eq_sum_rankOne hH b hlim hev ε₀).2
  have hs_iff : ∀ k : κ, k ∈ s ↔ lam k = ε₀ := fun k => by
    simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
  have hsum_full := summable_neg_log_one_sub_div hH b hev hlam_ge hq hv htc
  let f_rem : κ → ℝ := fun k =>
    if lam k = ε₀ then 0 else -(Real.log (1 - z * q * Real.exp (-β * lam k))) / q
  have hterm_nn : ∀ k : κ, 0 ≤ -(Real.log (1 - z * q * Real.exp (-β * lam k))) / q := fun k =>
    neg_log_one_sub_div_nonneg hq hv (hlam_ge k)
  have hsum_rem : Summable f_rem :=
    Summable.of_nonneg_of_le
      (fun k => by dsimp [f_rem]; split_ifs <;> [exact le_rfl; exact hterm_nn k])
      (fun k => by dsimp [f_rem]; split_ifs <;> [exact hterm_nn k; exact le_rfl]) hsum_full
  let U : Set ℝ := if q < 0 then Set.univ else {x : ℝ | 0 < 1 - z * q * Real.exp (-β * x)}
  have hU_open : IsOpen U := by
    dsimp [U]
    split_ifs
    · exact isOpen_univ
    · exact isOpen_lt continuous_const (by fun_prop)
  have hε₀_U : ε₀ ∈ U := by
    dsimp [U]
    split_ifs with hqn
    · trivial
    · change 0 < 1 - z * q * Real.exp (-β * ε₀)
      have hqp : 0 < q := lt_of_le_of_ne (not_lt.mp hqn) hq.symm
      have hr : z * q * Real.exp (-β * minSpectrum H) < 1 :=
        hv.2.2.resolve_left (not_le_of_gt hqp)
      have hle_exp : Real.exp (-β * ε₀) ≤ Real.exp (-β * minSpectrum H) := by
        rw [Real.exp_le_exp]
        exact mul_le_mul_of_nonpos_left
          (minSpectrum_le_of_mem_realSpectrum_of_bddBelow hH_bd hε₀) (neg_nonpos.mpr hβ)
      have hmul : z * q * Real.exp (-β * ε₀) ≤ z * q * Real.exp (-β * minSpectrum H) :=
        mul_le_mul_of_nonneg_left hle_exp (mul_nonneg hz hqp.le)
      linarith
  refine ⟨U, ∑' k : κ, f_rem k, hU_open, hε₀_U, fun x hx => ?_⟩
  let Q := perturbEigenvalue H hH ε₀ x
  have hQ_sa := isSelfAdjoint_perturbEigenvalue hH ε₀ x
  have hQ_bd := isSpectralBddBelow_perturbEigenvalue hH hH_bd hH_cr ε₀ x
  have hQ_ev := perturbEigenvalue_eigenbasis hH b hev ε₀ x
  let lam' : κ → ℝ := fun k => if lam k = ε₀ then x else lam k
  have hQ_min : ∀ k : κ, minSpectrum Q ≤ lam' k := fun k =>
    minSpectrum_le_of_mem_realSpectrum_of_bddBelow hQ_bd
      (mem_realSpectrum_iff.mpr (eigenvalue_mem_spectrum (b.orthonormal.ne_zero k) (hQ_ev k)))
  have hQ_valid : ValidQuonRegion (minSpectrum Q) q β z := by
    refine ⟨hβ, hz, ?_⟩
    rcases lt_or_gt_of_ne hq with hqn | hqp
    · exact Or.inl hqn.le
    · refine Or.inr ?_
      have hmin_le := min_le_minSpectrum_perturbEigenvalue hH hH_bd hH_cr hε₀ x
      have hle_exp : Real.exp (-β * minSpectrum Q) ≤ Real.exp (-β * min (minSpectrum H) x) := by
        rw [Real.exp_le_exp]
        exact mul_le_mul_of_nonpos_left hmin_le (neg_nonpos.mpr hβ)
      have hlt_min : z * q * Real.exp (-β * min (minSpectrum H) x) < 1 := by
        rcases min_cases (minSpectrum H) x with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]
          exact hv.2.2.resolve_left (not_le_of_gt hqp)
        · rw [hm]
          dsimp [U] at hx
          rw [ite_eq_right (not_lt.mpr hqp.le)] at hx
          change 0 < 1 - z * q * Real.exp (-β * x) at hx
          linarith
      exact (mul_le_mul_of_nonneg_left hle_exp (mul_nonneg hz hqp.le)).trans_lt hlt_min
  rw [log_grandPartition_eq_tsum hQ_sa b hQ_ev hQ_min hQ_valid, ite_eq_right hq]
  let f_s : κ → ℝ := fun k =>
    if lam k = ε₀ then -(Real.log (1 - z * q * Real.exp (-β * x))) / q else 0
  have hsum_s : Summable f_s :=
    summable_of_ne_finset_zero (s := s) fun k hk => by
      dsimp [f_s]
      exact ite_eq_right ((not_iff_not.mpr (hs_iff k)).mp hk)
  have htsum_eq :
      (∑' k : κ, -(Real.log (1 - z * q * Real.exp (-β * lam' k))) / q) =
        (∑' k : κ, f_s k) + ∑' k : κ, f_rem k := by
    rw [← hsum_s.tsum_add hsum_rem]
    refine tsum_congr fun k => ?_
    dsimp [lam', f_s, f_rem]
    split_ifs <;> ring
  have htsum_s :
      (∑' k : κ, f_s k) =
        (multiplicity H hH ε₀ : ℝ) * (-(Real.log (1 - z * q * Real.exp (-β * x))) / q) := by
    rw [tsum_eq_sum (s := s)]
    · rw [Finset.sum_congr rfl fun k hk => ?_, Finset.sum_const, nsmul_eq_mul, hmult]
      dsimp [f_s]
      exact ite_eq_left ((hs_iff k).mp hk)
    · intro k hk
      dsimp [f_s]
      exact ite_eq_right ((not_iff_not.mpr (hs_iff k)).mp hk)
  rw [htsum_eq, htsum_s]

/-- **Proposition 4.2 (`\label{PropN}`, derivative form, `main.tex:666-704`)**:
for any fixed eigenvalue $\varepsilon_0 \in \sigma(H)$,
$\frac{d}{dx}\big|_{x=\varepsilon_0} \ln Z_q(H_{\varepsilon_0}(x); \beta, z)
= -\beta n_q(\varepsilon_0)$.
-/
theorem hasDerivAt_log_grandPartition_perturbEigenvalue {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {ε₀ q β z : ℝ} (hε₀ : ε₀ ∈ realSpectrum H) (hβ : 0 ≤ β) (hz : 0 < z)
    (hv : ValidQuonRegion (minSpectrum H) q β z) (htc : IsGibbsTraceClass H hH β) :
    HasDerivAt (fun x : ℝ => Real.log (grandPartition (perturbEigenvalue H hH ε₀ x)
        (isSelfAdjoint_perturbEigenvalue hH ε₀ x) q β z))
      (-β * occNum H hH q β z ε₀) ε₀ := by
  by_cases hq0 : q = 0
  · subst hq0
    obtain ⟨C, hC⟩ := partitionFunc_perturbEigenvalue_split hH hH_bd hH_cr hβ htc
    have heq : (fun x : ℝ => Real.log (grandPartition (perturbEigenvalue H hH ε₀ x)
        (isSelfAdjoint_perturbEigenvalue hH ε₀ x) 0 β z)) =
        fun x : ℝ => z * ((multiplicity H hH ε₀ : ℝ) * Real.exp (-β * x) + C) := by
      ext x
      rw [grandPartition_zero, grandPartitionBoltzmann_def, Real.log_exp, (hC x).2]
    rw [heq]
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-β * x)) (-β * Real.exp (-β * ε₀)) ε₀ :=
      ((hasDerivAt_id' ε₀).const_mul (-β)).exp.congr_deriv (by simp; ring)
    refine (((hexp.const_mul (multiplicity H hH ε₀ : ℝ)).add_const C).const_mul z).congr_deriv ?_
    rw [occNum_def, occNumSingle_eq_mul_exp_neg 0 β hz]
    ring
  · obtain ⟨U, C, hU_open, hε₀_U, hsplit⟩ :=
      log_grandPartition_perturbEigenvalue_split_near hH hH_bd hH_cr hε₀ hq0 hβ hz.le hv htc
    have hev : (fun x : ℝ =>
        (multiplicity H hH ε₀ : ℝ) *
          (-(Real.log (1 - z * q * Real.exp (-β * x))) / q) + C) =ᶠ[𝓝 ε₀]
        (fun x : ℝ => Real.log (grandPartition (perturbEigenvalue H hH ε₀ x)
          (isSelfAdjoint_perturbEigenvalue hH ε₀ x) q β z)) :=
      Filter.Eventually.mono (hU_open.mem_nhds hε₀_U) fun x hx => (hsplit x hx).symm
    have harg_pos : 0 < 1 - z * q * Real.exp (-β * ε₀) := by
      rcases lt_or_gt_of_ne hq0 with hqn | hqp
      · have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz.le hqn.le)
          (Real.exp_pos (-β * ε₀)).le
        linarith
      · have hr : z * q * Real.exp (-β * minSpectrum H) < 1 :=
          hv.2.2.resolve_left (not_le_of_gt hqp)
        have hle_exp : Real.exp (-β * ε₀) ≤ Real.exp (-β * minSpectrum H) := by
          rw [Real.exp_le_exp]
          exact mul_le_mul_of_nonpos_left
            (minSpectrum_le_of_mem_realSpectrum_of_bddBelow hH_bd hε₀) (neg_nonpos.mpr hβ)
        have hmul := mul_le_mul_of_nonneg_left hle_exp (mul_nonneg hz.le hqp.le)
        linarith
    have hinner : HasDerivAt (fun x : ℝ => 1 - z * q * Real.exp (-β * x))
        (z * q * (β * Real.exp (-β * ε₀))) ε₀ := by
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-β * x)) (-β * Real.exp (-β * ε₀)) ε₀ :=
        ((hasDerivAt_id' ε₀).const_mul (-β)).exp.congr_deriv (by simp; ring)
      exact ((hexp.const_mul (z * q)).const_sub 1).congr_deriv (by ring)
    have hlog :=
      (((hinner.log harg_pos.ne').fun_neg.div_const q).const_mul
        (multiplicity H hH ε₀ : ℝ)).add_const C
    refine (hlog.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [occNum_def, occNumSingle_eq_mul_exp_neg q β hz]
    field_simp [hq0]

/-- **Proposition 4.2 (`\label{PropN}`, `main.tex:670`)**:
$-\frac{1}{\beta} \frac{\partial \ln Z_q}{\partial \varepsilon_0} = n_q(\varepsilon_0)$ for
$\varepsilon_0 \in \sigma(H)$ and $\beta > 0$. -/
theorem neg_inv_beta_mul_deriv_log_grandPartition_eq_occNum {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {ε₀ q β z : ℝ} (hε₀ : ε₀ ∈ realSpectrum H) (hβ : 0 < β) (hz : 0 < z)
    (hv : ValidQuonRegion (minSpectrum H) q β z) (htc : IsGibbsTraceClass H hH β) :
    -(β⁻¹) * deriv (fun x : ℝ => Real.log (grandPartition (perturbEigenvalue H hH ε₀ x)
        (isSelfAdjoint_perturbEigenvalue hH ε₀ x) q β z)) ε₀ =
      occNum H hH q β z ε₀ := by
  rw [(hasDerivAt_log_grandPartition_perturbEigenvalue hH hH_bd hH_cr hε₀ hβ.le hz hv htc).deriv]
  field_simp [hβ.ne']

end Proposition42

/-! ### Part 4: Proposition 4.3 (`main.tex:708-723`) — Uniform Limit as `q → 0` -/

section Proposition43

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- On the strip $[\beta_0, \infty) \times [0, \delta]$ with $\beta_0 > 0$ and
$0 \le \delta < e^{\beta_0 \min \sigma(H)}$, `ValidQuonRegion` holds for all $q \in [-1, 1]$. -/
theorem validQuonRegion_on_strip [Nontrivial ℋ] {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_nn : H.IsNonnegative) (hH_cr : H.HasCompactResolvent)
    {β₀ δ q β z : ℝ} (hβ₀ : 0 < β₀) (hδ : δ < Real.exp (β₀ * minSpectrum H))
    (hq : q ∈ Set.Icc (-1 : ℝ) 1) (hβ : β ∈ Set.Ici β₀) (hz : z ∈ Set.Icc (0 : ℝ) δ) :
    ValidQuonRegion (minSpectrum H) q β z := by
  have hm_nn : 0 ≤ minSpectrum H := minSpectrum_nonneg hH hH_nn hH_cr
  have hβ_pos : 0 ≤ β := hβ₀.le.trans hβ
  refine ⟨hβ_pos, hz.1, ?_⟩
  rcases le_or_gt q 0 with hq0 | hqp
  · exact Or.inl hq0
  · refine Or.inr ?_
    have hexp_le : Real.exp (-β * minSpectrum H) ≤ Real.exp (-β₀ * minSpectrum H) := by
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right (neg_le_neg hβ) hm_nn
    have hzq : z * q ≤ δ := by
      nlinarith [hz.1, hz.2, hqp, hq.2]
    have h1 : z * q * Real.exp (-β * minSpectrum H) ≤ δ * Real.exp (-β₀ * minSpectrum H) :=
      (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hz.1 hqp.le)).trans
        (mul_le_mul_of_nonneg_right hzq (Real.exp_pos _).le)
    have h2 : δ * Real.exp (-β₀ * minSpectrum H) < 1 := by
      have := mul_lt_mul_of_pos_right hδ (Real.exp_pos (-β₀ * minSpectrum H))
      rwa [← Real.exp_add, show β₀ * minSpectrum H + -β₀ * minSpectrum H = 0 by ring,
        Real.exp_zero] at this
    exact h1.trans_lt h2

/-- Under `H.IsNonnegative` and `IsGibbsTraceClass H hH β₀`, every $\beta \ge \beta_0 > 0$
satisfies `IsGibbsTraceClass H hH β`. -/
theorem isGibbsTraceClass_on_strip [Nontrivial ℋ] {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_nn : H.IsNonnegative) (hH_cr : H.HasCompactResolvent)
    {β₀ β : ℝ} (hβ₀ : 0 < β₀) (htc : IsGibbsTraceClass H hH β₀) (hβ : β ∈ Set.Ici β₀) :
    IsGibbsTraceClass H hH β :=
  isGibbsTraceClass_mono hH hH_nn hH_cr hβ₀.le hβ htc

private lemma neg_log_one_sub_sub_nonneg {u : ℝ} (hu : u < 1) :
    0 ≤ -Real.log (1 - u) - u := by
  linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hu)]

private lemma neg_log_one_sub_sub_le_sq_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -Real.log (1 - u) - u ≤ u ^ 2 := by
  let f : ℝ → ℝ := fun t => t ^ 2 + t + Real.log (1 - t)
  have hd : ∀ t ∈ Set.Ico (0 : ℝ) (3 / 4),
      HasDerivAt f (2 * t + 1 - (1 - t)⁻¹) t := fun t ht => by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hlog := ((hasDerivAt_id' t).const_sub 1).log h1t.ne'
    have hpoly := ((hasDerivAt_id' t).pow 2).fun_add (hasDerivAt_id' t)
    exact (hpoly.fun_add hlog).congr_deriv (by simp [div_eq_mul_inv]; ring)
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · exact ContinuousOn.add (by fun_prop) (ContinuousOn.log (by fun_prop) fun t ht => by
        linarith [ht.2])
    · intro t ht
      have ht_mem : t ∈ Set.Ico (0 : ℝ) (3 / 4) := by
        have hsub := interior_subset ht
        exact ⟨hsub.1, by linarith [hsub.2]⟩
      exact (hd t ht_mem).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_sub := interior_subset ht
      have ht_mem : t ∈ Set.Ico (0 : ℝ) (3 / 4) := ⟨ht_sub.1, by linarith [ht_sub.2]⟩
      rw [(hd t ht_mem).deriv]
      have h1t : 0 < 1 - t := by linarith [ht_sub.2]
      have heq : 2 * t + 1 - (1 - t)⁻¹ = t * (1 - 2 * t) / (1 - t) := by
        field_simp [h1t.ne']
        ring
      rw [heq]
      exact div_nonneg (mul_nonneg ht_sub.1 (by linarith [ht_sub.2])) h1t.le
  have h0 := hmono (Set.left_mem_Icc.mpr (by norm_num)) ⟨hu0, hu1⟩ hu0
  dsimp [f] at h0
  norm_num at h0
  linarith

private lemma neg_log_one_sub_sub_le_sq_nonpos {u : ℝ} (hu : u ≤ 0) :
    -Real.log (1 - u) - u ≤ u ^ 2 := by
  let x : ℝ := -u
  have hx : 0 ≤ x := neg_nonneg.mpr hu
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f ((1 + t)⁻¹ - (1 - t)) t := fun t ht =>
    (by simpa using ((hasDerivAt_id' t).const_add 1).log (by linarith [Set.mem_Ici.mp ht]) :
      HasDerivAt (fun s => Real.log (1 + s)) (1 + t)⁻¹ t).fun_sub
      (by simpa using (hasDerivAt_id' t).fun_sub (((hasDerivAt_id' t).pow 2).div_const 2))
  have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t ht => ((ContinuousOn.log (by fun_prop) fun s hs => by
      linarith [Set.mem_Ici.mp hs]).sub (by fun_prop)) t ht)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht => by
      have ht0 : 0 < t := by simpa [interior_Ici] using ht
      rw [(hd t ht0.le).deriv, show (1 + t)⁻¹ - (1 - t) = t ^ 2 / (1 + t) by
        field_simp [(by linarith : 1 + t ≠ 0)]; ring]
      exact div_nonneg (sq_nonneg t) (by linarith)
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp [f, x] at h0
  norm_num at h0
  rw [show 1 - u = 1 + -u by ring]
  nlinarith [sq_nonneg u]

private lemma abs_neg_log_one_sub_sub_le_sq {u : ℝ} (hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    |-Real.log (1 - u) - u| ≤ u ^ 2 := by
  have hnn : 0 ≤ -Real.log (1 - u) - u := neg_log_one_sub_sub_nonneg (by linarith [hu.2])
  rw [abs_of_nonneg hnn]
  rcases le_or_gt u 0 with hu0 | hu0
  · exact neg_log_one_sub_sub_le_sq_nonpos hu0
  · exact neg_log_one_sub_sub_le_sq_nonneg hu0.le hu.2

private lemma tsum_sq_le_sq_tsum {κ : Type*} {c : κ → ℝ} (hc_nn : ∀ k, 0 ≤ c k)
    (hc_sum : Summable c) :
    (∑' k : κ, c k ^ 2) ≤ (∑' k : κ, c k) ^ 2 := by
  have hc_le : ∀ k : κ, c k ≤ ∑' j : κ, c j := fun k => hc_sum.le_tsum k fun j _ => hc_nn j
  have hsum_sq : Summable (fun k : κ => c k ^ 2) :=
    (hc_sum.mul_left (∑' j : κ, c j)).of_nonneg_of_le (fun _ => sq_nonneg _) fun k => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hc_le k) (hc_nn k)
  calc ∑' k : κ, c k ^ 2
      ≤ ∑' k : κ, (∑' j : κ, c j) * c k :=
        hsum_sq.tsum_le_tsum
          (fun k => by rw [sq]; exact mul_le_mul_of_nonneg_right (hc_le k) (hc_nn k))
          (hc_sum.mul_left _)
    _ = (∑' k : κ, c k) ^ 2 := by
        rw [hc_sum.tsum_mul_left, sq]

/-- **Proposition 4.3 (logarithmic uniform estimate, `main.tex:720-722`)**:
for $|q| \le 1/2$ and $(\beta, z) \in [\beta_0, \infty) \times [0, \delta]$,
$|\ln Z_q(\beta, z) - \ln Z_0(\beta, z)| \le |q| (\delta \zeta(\beta_0))^2$. -/
theorem abs_log_grandPartition_sub_boltzmann_le [Nontrivial ℋ] {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_nn : H.IsNonnegative) (hH_cr : H.HasCompactResolvent)
    {β₀ δ q β z : ℝ} (hβ₀ : 0 < β₀) (hδ : δ < Real.exp (β₀ * minSpectrum H))
    (htc : IsGibbsTraceClass H hH β₀) (hq : |q| ≤ 1 / 2)
    (hβ : β ∈ Set.Ici β₀) (hz : z ∈ Set.Icc (0 : ℝ) δ) :
    |Real.log (grandPartition H hH q β z) - Real.log (grandPartitionBoltzmann H hH β z)| ≤
      |q| * (δ * partitionFunc H hH β₀) ^ 2 := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [grandPartition_zero]
  have hq_mem : q ∈ Set.Icc (-1 : ℝ) 1 := by
    have hab := abs_le.mp hq
    exact ⟨by linarith, by linarith⟩
  have hv := validQuonRegion_on_strip hH hH_nn hH_cr hβ₀ hδ hq_mem hβ hz
  have htc_β := isGibbsTraceClass_on_strip hH hH_nn hH_cr hβ₀ htc hβ
  have hm_nn : 0 ≤ minSpectrum H := minSpectrum_nonneg hH hH_nn hH_cr
  have hβ_nn : 0 ≤ β := hβ₀.le.trans hβ
  obtain ⟨κ, b, lam, -, hlam_ge, -, hev⟩ := exists_eigenbasis_of_isSpectralBddBelow hH
    (isSpectralBddBelow_of_isNonnegative hH hH_nn) hH_cr
  let c : κ → ℝ := fun k => Real.exp (-β * lam k)
  have hc_nn : ∀ k, 0 ≤ c k := fun k => (Real.exp_pos _).le
  have hc_sum : Summable c := (isGibbsTraceClass_iff_summable hH b hev hlam_ge hβ_nn).mp htc_β
  have hsum_log : Summable (fun k : κ => -(Real.log (1 - z * q * c k)) / q) :=
    summable_neg_log_one_sub_div hH b hev hlam_ge hq0 hv htc_β
  have hsum_diff : Summable (fun k : κ => -(Real.log (1 - z * q * c k)) / q - z * c k) :=
    hsum_log.sub (hc_sum.mul_left z)
  have hlog_q := log_grandPartition_eq_tsum hH b hev hlam_ge hv
  rw [ite_eq_right hq0] at hlog_q
  have hlog_0 : Real.log (grandPartitionBoltzmann H hH β z) = ∑' k : κ, z * c k := by
    rw [grandPartitionBoltzmann_def, Real.log_exp, partitionFunc_eq_tsum hH b hev hlam_ge hβ_nn,
      ← hc_sum.tsum_mul_left]
  rw [hlog_q, hlog_0, ← hsum_log.tsum_sub (hc_sum.mul_left z)]
  have hterm : ∀ k : κ,
      |-(Real.log (1 - z * q * c k)) / q - z * c k| ≤ |q| * z ^ 2 * c k ^ 2 := by
    intro k
    have hc_le : c k ≤ Real.exp (-β₀ * minSpectrum H) := by
      have h1 : Real.exp (-β * lam k) ≤ Real.exp (-β * minSpectrum H) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hlam_ge k) (neg_nonpos.mpr hβ_nn))
      have h2 : Real.exp (-β * minSpectrum H) ≤ Real.exp (-β₀ * minSpectrum H) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hβ) hm_nn)
      exact h1.trans h2
    have hzc_lt : z * c k ≤ 1 := by
      have h1 : z * c k ≤ δ * Real.exp (-β₀ * minSpectrum H) :=
        mul_le_mul hz.2 hc_le (hc_nn k) (hz.1.trans hz.2)
      have h2 : δ * Real.exp (-β₀ * minSpectrum H) < 1 := by
        have := mul_lt_mul_of_pos_right hδ (Real.exp_pos (-β₀ * minSpectrum H))
        rwa [← Real.exp_add, show β₀ * minSpectrum H + -β₀ * minSpectrum H = 0 by ring,
          Real.exp_zero] at this
      exact h1.trans h2.le
    have hu_mem : z * q * c k ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      have habs : |z * q * c k| ≤ 1 / 2 := by
        rw [show z * q * c k = q * (z * c k) by ring, abs_mul,
          abs_of_nonneg (mul_nonneg hz.1 (hc_nn k))]
        exact (mul_le_mul hq hzc_lt (mul_nonneg hz.1 (hc_nn k)) (by norm_num)).trans_eq
          (mul_one _)
      exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
    have hdiv_eq : -(Real.log (1 - z * q * c k)) / q - z * c k =
        (-Real.log (1 - z * q * c k) - z * q * c k) / q := by
      field_simp [hq0]
    rw [hdiv_eq, abs_div]
    have hsq_step := div_le_div_of_nonneg_right (abs_neg_log_one_sub_sub_le_sq hu_mem)
      (abs_pos.mpr hq0).le
    refine hsq_step.trans_eq ?_
    rw [mul_pow, mul_pow, show (z ^ 2 * q ^ 2 * c k ^ 2) / |q| =
        (q ^ 2 / |q|) * z ^ 2 * c k ^ 2 by ring,
      ← sq_abs q, sq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hq0)]
  have hsum_bd : Summable (fun k : κ => |q| * z ^ 2 * c k ^ 2) := by
    have hc_le : ∀ k : κ, c k ≤ ∑' j : κ, c j := fun k => hc_sum.le_tsum k fun j _ => hc_nn j
    have hsum_sq : Summable (fun k : κ => c k ^ 2) :=
      (hc_sum.mul_left (∑' j : κ, c j)).of_nonneg_of_le (fun _ => sq_nonneg _) fun k => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hc_le k) (hc_nn k)
    exact hsum_sq.mul_left (|q| * z ^ 2)
  have hnorm_sum :
      |∑' k : κ, (-(Real.log (1 - z * q * c k)) / q - z * c k)| ≤
        ∑' k : κ, |q| * z ^ 2 * c k ^ 2 := by
    have h1 : ‖∑' k : κ, (-(Real.log (1 - z * q * c k)) / q - z * c k)‖ ≤
        ∑' k : κ, ‖-(Real.log (1 - z * q * c k)) / q - z * c k‖ :=
      norm_tsum_le_tsum_norm hsum_diff.norm
    have h2 : ∑' k : κ, ‖-(Real.log (1 - z * q * c k)) / q - z * c k‖ ≤
        ∑' k : κ, |q| * z ^ 2 * c k ^ 2 :=
      hsum_diff.norm.tsum_le_tsum (fun k => by simpa [Real.norm_eq_abs] using hterm k) hsum_bd
    simpa [Real.norm_eq_abs] using h1.trans h2
  refine hnorm_sum.trans ?_
  rw [tsum_mul_left]
  have hsq_tsum := tsum_sq_le_sq_tsum hc_nn hc_sum
  rw [← partitionFunc_eq_tsum hH b hev hlam_ge hβ_nn] at hsq_tsum
  have hanti : partitionFunc H hH β ≤ partitionFunc H hH β₀ :=
    partitionFunc_antitone hH hH_nn hH_cr hβ₀.le hβ htc
  have hζ_nn : 0 ≤ partitionFunc H hH β := partitionFunc_nonneg H hH hβ_nn
  have hmul_le : z * partitionFunc H hH β ≤ δ * partitionFunc H hH β₀ :=
    mul_le_mul hz.2 hanti hζ_nn (hz.1.trans hz.2)
  have hsq_le : z ^ 2 * partitionFunc H hH β ^ 2 ≤ (δ * partitionFunc H hH β₀) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hz.1 hζ_nn) hmul_le 2
  calc |q| * z ^ 2 * ∑' k : κ, c k ^ 2
      ≤ |q| * z ^ 2 * partitionFunc H hH β ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_tsum (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    _ = |q| * (z ^ 2 * partitionFunc H hH β ^ 2) := by ring
    _ ≤ |q| * (δ * partitionFunc H hH β₀) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (abs_nonneg _)

/-- **Proposition 4.3 (`main.tex:708-723`)**:
$Z_q(\beta, z) \to Z_0(\beta, z)$ as $q \to 0$, uniformly on every strip
$[\beta_0, \infty) \times [0, \delta]$ with $\beta_0 > 0$ and
$\delta < e^{\beta_0 \min \sigma(H)}$. -/
theorem tendstoUniformlyOn_grandPartition_zero [Nontrivial ℋ] {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_nn : H.IsNonnegative) (hH_cr : H.HasCompactResolvent)
    {β₀ δ : ℝ} (hβ₀ : 0 < β₀) (hδ : δ < Real.exp (β₀ * minSpectrum H))
    (htc : IsGibbsTraceClass H hH β₀) :
    TendstoUniformlyOn (fun q (p : ℝ × ℝ) => grandPartition H hH q p.1 p.2)
      (fun p => grandPartitionBoltzmann H hH p.1 p.2)
      (𝓝 0) (Set.Ici β₀ ×ˢ Set.Icc 0 δ) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let M : ℝ := max δ 0 * partitionFunc H hH β₀
  let K : ℝ := M + M ^ 2
  let C : ℝ := Real.exp K * M ^ 2 + 1
  have hC : 0 < C := by positivity
  let r : ℝ := min (1 / 2) (ε / C)
  have hr : 0 < r := lt_min (by norm_num) (div_pos hε hC)
  refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) hr) fun q hq p hp => ?_
  have hq_abs : |q| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hq
  have hq_half : |q| ≤ 1 / 2 := (hq_abs.trans_le (min_le_left _ _)).le
  have hδ_nn : 0 ≤ δ := hp.2.1.trans hp.2.2
  have hM_eq : M = δ * partitionFunc H hH β₀ := by dsimp [M]; rw [max_eq_left hδ_nn]
  have hlog_err :=
    abs_log_grandPartition_sub_boltzmann_le hH hH_nn hH_cr hβ₀ hδ htc hq_half hp.1 hp.2
  have hanti : partitionFunc H hH p.1 ≤ partitionFunc H hH β₀ :=
    partitionFunc_antitone hH hH_nn hH_cr hβ₀.le hp.1 htc
  have hβp_nn : 0 ≤ p.1 := hβ₀.le.trans hp.1
  have hL0_le : Real.log (grandPartitionBoltzmann H hH p.1 p.2) ≤ M := by
    rw [grandPartitionBoltzmann_def, Real.log_exp, hM_eq]
    exact mul_le_mul hp.2.2 hanti (partitionFunc_nonneg H hH hβp_nn) hδ_nn
  have hL0_K : Real.log (grandPartitionBoltzmann H hH p.1 p.2) ≤ K := by
    dsimp [K]
    linarith [sq_nonneg M]
  have hLq_K : Real.log (grandPartition H hH q p.1 p.2) ≤ K := by
    have h1 := (abs_sub_le_iff.mp hlog_err).1
    have h2 : |q| * (δ * partitionFunc H hH β₀) ^ 2 ≤ M ^ 2 := by
      rw [← hM_eq]
      nlinarith [sq_nonneg M]
    dsimp [K]
    linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.exp) (s := Set.Iic K)
    (fun t _ => Real.differentiableAt_exp)
    (fun t ht => by
      rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ht)
    (convex_Iic K) hL0_K hLq_K
  have hgp0_pos : 0 < grandPartitionBoltzmann H hH p.1 p.2 := by
    rw [grandPartitionBoltzmann_def]
    exact Real.exp_pos _
  rw [Real.exp_log hgp0_pos, Real.exp_log (grandPartition_pos H hH q p.1 p.2), Real.norm_eq_abs,
    Real.norm_eq_abs] at hmvt
  rw [Real.dist_eq, abs_sub_comm]
  have hstep : Real.exp K * |Real.log (grandPartition H hH q p.1 p.2) -
      Real.log (grandPartitionBoltzmann H hH p.1 p.2)| ≤ (Real.exp K * M ^ 2) * |q| := by
    calc Real.exp K * |Real.log (grandPartition H hH q p.1 p.2) -
          Real.log (grandPartitionBoltzmann H hH p.1 p.2)|
        ≤ Real.exp K * (|q| * (δ * partitionFunc H hH β₀) ^ 2) :=
          mul_le_mul_of_nonneg_left hlog_err (Real.exp_pos _).le
      _ = (Real.exp K * M ^ 2) * |q| := by rw [← hM_eq]; ring
  have hlt_eps : (Real.exp K * M ^ 2) * |q| < ε := by
    have h1 : (Real.exp K * M ^ 2) * |q| ≤ C * |q| :=
      mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (abs_nonneg _)
    have h2 : C * |q| < C * (ε / C) :=
      mul_lt_mul_of_pos_left (hq_abs.trans_le (min_le_right _ _)) hC
    have h3 : C * (ε / C) = ε := mul_div_cancel₀ ε hC.ne'
    linarith
  exact hmvt.trans_lt (hstep.trans_lt hlt_eps)

end Proposition43

/-! ### Part 5: Landau Potential, Fugacity Derivative, and `\eqref{pivu}` (Erratum #2) -/

section LandauPotential

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- At $q = 0$, the Landau grand potential equals
$\Omega_0(\beta, z) = -\beta^{-1} z \zeta(\beta)$ (`main.tex:738`). -/
theorem landauPotential_zero (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β z : ℝ) :
    landauPotential H hH 0 β z = -(β⁻¹) * (z * partitionFunc H hH β) := by
  rw [landauPotential_def, grandPartition_zero, grandPartitionBoltzmann_def, Real.log_exp]

/-- For $q \ne 0$, $-\Omega_q(\beta, z) = -\beta^{-1}
\frac{\mathrm{Tr}\ln(I - z q e^{-\beta H})}{q}$ (`\eqref{pivu0}`, `main.tex:736`, identifying
$-\Omega_q = PV$ and $\beta^{-1} = k_B T$). -/
theorem neg_landauPotential_ne_zero (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {q : ℝ} (hq : q ≠ 0)
    (β z : ℝ) :
    -(landauPotential H hH q β z) = -(β⁻¹) * ((logOneSubOp H hH q β z).operatorTrace.re / q) := by
  rw [landauPotential_def, grandPartition_def, ite_eq_right hq, Real.log_exp]
  ring

/-- **Boltzmann ideal gas law (`main.tex:738, 742`)**:
for $q = 0$, $\beta > 0$, and $z \ge 0$, $-\Omega_0(\beta, z) = N / \beta$
(i.e., $PV = N k_B T$). -/
theorem boltzmann_ideal_gas_law (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {β z : ℝ}
    (hβ : 0 < β) (hz : 0 ≤ z) :
    -(landauPotential H hH 0 β z) = totalNum H hH 0 β z / β := by
  rw [landauPotential_zero, totalNum_zero H hH hβ.le hz]
  ring

/-- **Fugacity derivative of $\ln Z_q$ (`\eqref{occq0}` multi-mode, `main.tex:741-752`)**:
for any $q \in \mathbb{R}$, $\beta \ge 0$, and $z > 0$ in `ValidQuonRegion`,
$\partial_z \ln Z_q(\beta, z) = N / z$. -/
theorem hasDerivAt_log_grandPartition_fugacity {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {q β z : ℝ} (hβ : 0 ≤ β) (hz : 0 < z)
    (hv : ValidQuonRegion (minSpectrum H) q β z) (htc : IsGibbsTraceClass H hH β) :
    HasDerivAt (fun w : ℝ => Real.log (grandPartition H hH q β w))
      (totalNum H hH q β z / z) z := by
  by_cases hq0 : q = 0
  · subst hq0
    have heq : (fun w : ℝ => Real.log (grandPartition H hH 0 β w)) =
        fun w : ℝ => w * partitionFunc H hH β := by
      ext w
      rw [grandPartition_zero, grandPartitionBoltzmann_def, Real.log_exp]
    rw [heq, totalNum_zero H hH hβ hz.le, mul_div_cancel_left₀ _ hz.ne']
    simpa using (hasDerivAt_id z).mul_const (partitionFunc H hH β)
  · obtain ⟨κ, b, lam, -, hlam_ge, _, hev⟩ :=
      exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
    let c : κ → ℝ := fun k => Real.exp (-β * lam k)
    have hc_nn : ∀ k, 0 ≤ c k := fun k => (Real.exp_pos _).le
    have hc_sum : Summable c := (isGibbsTraceClass_iff_summable hH b hev hlam_ge hβ).mp htc
    have hdom : ∃ a b₀ δ : ℝ, a < z ∧ z < b₀ ∧ 0 < δ ∧
        (∀ w ∈ Set.Ioo a b₀, ValidQuonRegion (minSpectrum H) q β w) ∧
        (∀ k w, w ∈ Set.Ioo a b₀ → δ ≤ 1 - w * q * c k) := by
      rcases lt_or_gt_of_ne hq0 with hqn | hqp
      · refine ⟨z / 2, z + 1, 1, by linarith, by linarith, zero_lt_one, ?_, ?_⟩
        · intro w hw
          exact ⟨hβ, (by linarith [hw.1] : 0 < w).le, Or.inl hqn.le⟩
        · intro k w hw
          have hw_pos : 0 < w := by linarith [hw.1]
          have hnp : w * q * c k ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hw_pos.le hqn.le)
              (hc_nn k)
          linarith
      · have hr : z * q * Real.exp (-β * minSpectrum H) < 1 :=
          hv.2.2.resolve_left (not_le_of_gt hqp)
        let Zmax : ℝ := Real.exp (β * minSpectrum H) / q
        have hz_lt : z < Zmax := by
          rw [lt_div_iff₀ hqp]
          have hexp1 : Real.exp (-β * minSpectrum H) * Real.exp (β * minSpectrum H) = 1 := by
            rw [← Real.exp_add, show -β * minSpectrum H + β * minSpectrum H = 0 by ring,
              Real.exp_zero]
          calc z * q = z * q * Real.exp (-β * minSpectrum H) * Real.exp (β * minSpectrum H) := by
                rw [mul_assoc, hexp1, mul_one]
            _ < 1 * Real.exp (β * minSpectrum H) :=
                mul_lt_mul_of_pos_right hr (Real.exp_pos _)
            _ = Real.exp (β * minSpectrum H) := one_mul _
        let b₀ : ℝ := (z + Zmax) / 2
        have hzb : z < b₀ := by dsimp [b₀]; linarith
        have hbZ : b₀ < Zmax := by dsimp [b₀]; linarith
        have hbr : b₀ * q * Real.exp (-β * minSpectrum H) < 1 := by
          have hexp1 : Real.exp (β * minSpectrum H) * Real.exp (-β * minSpectrum H) = 1 := by
            rw [← Real.exp_add, show β * minSpectrum H + -β * minSpectrum H = 0 by ring,
              Real.exp_zero]
          exact (mul_lt_mul_of_pos_right ((lt_div_iff₀ hqp).mp hbZ)
            (Real.exp_pos _)).trans_eq hexp1
        refine ⟨z / 2, b₀, 1 - b₀ * q * Real.exp (-β * minSpectrum H),
          by linarith, hzb, sub_pos.mpr hbr, ?_, ?_⟩
        · intro w hw
          have hw_pos : 0 < w := by linarith [hw.1]
          have hwr : w * q * Real.exp (-β * minSpectrum H) < 1 := by
            have hw1 : w * (q * Real.exp (-β * minSpectrum H)) <
                b₀ * (q * Real.exp (-β * minSpectrum H)) :=
              mul_lt_mul_of_pos_right hw.2 (mul_pos hqp (Real.exp_pos _))
            linarith [mul_assoc w q (Real.exp (-β * minSpectrum H)),
              mul_assoc b₀ q (Real.exp (-β * minSpectrum H))]
          exact ⟨hβ, hw_pos.le, Or.inr hwr⟩
        · intro k w hw
          have hck : c k ≤ Real.exp (-β * minSpectrum H) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hlam_ge k) (neg_nonpos.mpr hβ))
          have hwq : w * q ≤ b₀ * q := mul_le_mul_of_nonneg_right hw.2.le hqp.le
          have hmul : w * q * c k ≤ b₀ * q * Real.exp (-β * minSpectrum H) :=
            mul_le_mul hwq hck (hc_nn k) (mul_nonneg (by linarith) hqp.le)
          linarith
    obtain ⟨a, b₀, δ, haz, hzb, hδ_pos, hvalid, hlow⟩ := hdom
    have hz_mem : z ∈ Set.Ioo a b₀ := ⟨haz, hzb⟩
    let F : κ → ℝ → ℝ := fun k w => -(Real.log (1 - w * q * c k)) / q
    let F' : κ → ℝ → ℝ := fun k w => c k / (1 - w * q * c k)
    have hderiv : ∀ k w, w ∈ Set.Ioo a b₀ → HasDerivAt (F k) (F' k w) w := by
      intro k w hw
      have hpos : 0 < 1 - w * q * c k := hδ_pos.trans_le (hlow k w hw)
      have hbase : HasDerivAt (fun y => 1 - y * q * c k) (-q * c k) w := by
        simpa using ((hasDerivAt_id w).mul_const q |>.mul_const (c k)).const_sub 1
      refine ((hbase.log hpos.ne').neg.div_const q).congr_deriv ?_
      dsimp [F']
      field_simp [hq0]
    have hbd : ∀ k w, w ∈ Set.Ioo a b₀ → ‖F' k w‖ ≤ δ⁻¹ * c k := by
      intro k w hw
      have hpos : 0 < 1 - w * q * c k := hδ_pos.trans_le (hlow k w hw)
      have hnn : 0 ≤ F' k w := div_nonneg (hc_nn k) hpos.le
      rw [Real.norm_of_nonneg hnn]
      exact (div_le_div_of_nonneg_left (hc_nn k) hδ_pos (hlow k w hw)).trans_eq
        (div_eq_inv_mul _ _)
    have hsum_z : Summable fun k : κ => F k z :=
      summable_neg_log_one_sub_div hH b hev hlam_ge hq0 hv htc
    have hda := hasDerivAt_tsum_of_isPreconnected (hc_sum.mul_left δ⁻¹) isOpen_Ioo
      isPreconnected_Ioo hderiv hbd hz_mem hsum_z hz_mem
    have hev_log : (fun w : ℝ => ∑' k : κ, F k w) =ᶠ[𝓝 z]
        (fun w : ℝ => Real.log (grandPartition H hH q β w)) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hz_mem) fun w hw => by
        dsimp [F, c]
        rw [log_grandPartition_eq_tsum hH b hev hlam_ge (hvalid w hw), ite_eq_right hq0]
    refine (hda.congr_of_eventuallyEq hev_log.symm).congr_deriv ?_
    rw [totalNum_eq_tsum hH b hev hlam_ge hz hv, ← tsum_div_const]
    refine tsum_congr fun k => ?_
    dsimp [F', c]
    rw [neg_mul, Real.exp_neg]
    have he : Real.exp (β * lam k) ≠ 0 := (Real.exp_pos _).ne'
    have hden : z⁻¹ * Real.exp (β * lam k) - q ≠ 0 := by
      have hpos := hδ_pos.trans_le (hlow k z hz_mem)
      intro h0
      have hzero : 1 - z * q * Real.exp (-β * lam k) = 0 := by
        rw [neg_mul, Real.exp_neg]
        calc 1 - z * q * (Real.exp (β * lam k))⁻¹
            = (z * (Real.exp (β * lam k))⁻¹) * (z⁻¹ * Real.exp (β * lam k) - q) := by
              field_simp [hz.ne', he]
          _ = 0 := by rw [h0, mul_zero]
      linarith
    field_simp [hz.ne', he, hden]

/-- **Fugacity derivative of the Landau grand potential (`main.tex:728, 742-752`)**:
$\partial_z \Omega_q(\beta, z) = -\frac{N}{\beta z}$. -/
theorem hasDerivAt_landauPotential_fugacity {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {q β z : ℝ} (hβ : 0 ≤ β) (hz : 0 < z)
    (hv : ValidQuonRegion (minSpectrum H) q β z) (htc : IsGibbsTraceClass H hH β) :
    HasDerivAt (fun w : ℝ => landauPotential H hH q β w)
      (-(totalNum H hH q β z / (β * z))) z := by
  have heq : (fun w : ℝ => landauPotential H hH q β w) =
      fun w : ℝ => -(β⁻¹) * Real.log (grandPartition H hH q β w) :=
    funext fun w => landauPotential_def H hH q β w
  rw [heq]
  refine ((hasDerivAt_log_grandPartition_fugacity hH hH_bd hH_cr hβ hz hv htc).const_mul
    (-(β⁻¹))).congr_deriv ?_
  ring

/-- **Repaired `\eqref{pivu}` (`main.tex:748-752`)**:
for all $q \in \mathbb{R}$, $\beta > 0$, and $z > 0$ in `ValidQuonRegion`,
$N = -\beta z \frac{\partial \Omega_q}{\partial z} = z \frac{\partial \ln Z_q}{\partial z}
= \sum_{\varepsilon \in \sigma(H)} n_q(\varepsilon)$,
restoring the missing factor $\beta = (k_B T)^{-1}$ in literal `\eqref{pivu}`. -/
theorem totalNum_eq_neg_beta_mul_z_deriv_landauPotential {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {q β z : ℝ} (hβ : 0 < β) (hz : 0 < z)
    (hv : ValidQuonRegion (minSpectrum H) q β z) (htc : IsGibbsTraceClass H hH β) :
    totalNum H hH q β z = -β * z * deriv (fun w => landauPotential H hH q β w) z ∧
      totalNum H hH q β z = z * deriv (fun w => Real.log (grandPartition H hH q β w)) z ∧
      totalNum H hH q β z = ∑' ε : realSpectrum H, occNum H hH q β z ε.1 := by
  have hd_log :=
    (hasDerivAt_log_grandPartition_fugacity hH hH_bd hH_cr hβ.le hz hv htc).deriv
  have hd_om :=
    (hasDerivAt_landauPotential_fugacity hH hH_bd hH_cr hβ.le hz hv htc).deriv
  refine ⟨?_, ?_, totalNum_eq_tsum_occNum hH hH_bd hH_cr hz hv htc⟩
  · rw [hd_om]
    field_simp [hβ.ne', hz.ne']
  · rw [hd_log]
    field_simp [hz.ne']

/-- General refutation of literal `\eqref{pivu}` (`N = -z ∂_z Ω_q`) whenever `β ≠ 1` and
`N > 0`. -/
theorem totalNum_ne_neg_z_deriv_landauPotential [Nontrivial ℋ] {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {q β z : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) (hz : 0 < z)
    (hv : ValidQuonRegion (minSpectrum H) q β z) (htc : IsGibbsTraceClass H hH β) :
    totalNum H hH q β z ≠ -z * deriv (fun w => landauPotential H hH q β w) z := by
  have hrep := (totalNum_eq_neg_beta_mul_z_deriv_landauPotential hH hH_bd hH_cr hβ hz hv htc).1
  have hN_pos : 0 < totalNum H hH q β z := by
    obtain ⟨κ, b, lam, -, hlam_ge, -, hev⟩ :=
      exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
    have hκ_ne : Nonempty κ := by
      by_contra h
      have he : IsEmpty κ := not_nonempty_iff.mp h
      obtain ⟨v, hv0⟩ := exists_ne (0 : ℋ)
      apply hv0
      apply b.repr.injective
      ext k
      exact IsEmpty.elim he k
    obtain ⟨k₀⟩ := hκ_ne
    have hmem := quonNumOp_mem_traceClass H hH hv htc
    have hsum : Summable (fun k : κ => (z⁻¹ * Real.exp (β * lam k) - q)⁻¹) := by
      refine (ContinuousLinearMap.summable_re_inner_of_mem_traceClass hmem b).congr fun k => ?_
      rw [quonNumOp_eigenbasis hH b hev hlam_ge hv k, inner_smul_right,
        inner_self_eq_norm_sq_to_K, b.orthonormal.1 k, RCLike.re_to_complex]
      simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one, Complex.ofReal_re,
        neg_mul, Real.exp_neg]
      have he : Real.exp (β * lam k) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hz.ne', he]
    have hterm_pos : ∀ k : κ, 0 < (z⁻¹ * Real.exp (β * lam k) - q)⁻¹ := fun k => by
      have h1 : 0 < 1 - z * q * Real.exp (-β * lam k) := by
        rcases le_or_gt q 0 with hq0 | hqp
        · have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz.le hq0)
            (Real.exp_pos (-β * lam k)).le
          linarith
        · have hr : z * q * Real.exp (-β * minSpectrum H) < 1 :=
            hv.2.2.resolve_left (not_le_of_gt hqp)
          have hexp_le : Real.exp (-β * lam k) ≤ Real.exp (-β * minSpectrum H) := by
            rw [Real.exp_le_exp]
            exact mul_le_mul_of_nonpos_left (hlam_ge k) (neg_nonpos.mpr hβ.le)
          have hmul := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hz.le hqp.le)
          linarith
      have heq : (z⁻¹ * Real.exp (β * lam k) - q)⁻¹ =
          z * Real.exp (-β * lam k) / (1 - z * q * Real.exp (-β * lam k)) := by
        rw [neg_mul, Real.exp_neg]
        have he : Real.exp (β * lam k) ≠ 0 := (Real.exp_pos _).ne'
        have hden : z⁻¹ * Real.exp (β * lam k) - q ≠ 0 := by
          intro h0
          have hzero : 1 - z * q * (Real.exp (β * lam k))⁻¹ = 0 := by
            calc 1 - z * q * (Real.exp (β * lam k))⁻¹
                = (z * (Real.exp (β * lam k))⁻¹) * (z⁻¹ * Real.exp (β * lam k) - q) := by
                  field_simp [hz.ne', he]
              _ = 0 := by rw [h0, mul_zero]
          rw [neg_mul, Real.exp_neg] at h1
          linarith
        field_simp [hz.ne', he, hden]
      rw [heq]
      exact div_pos (mul_pos hz (Real.exp_pos _)) h1
    rw [totalNum_eq_tsum hH b hev hlam_ge hz hv]
    exact hsum.tsum_pos (fun k => (hterm_pos k).le) k₀ (hterm_pos k₀)
  intro heq
  have hdiff : (1 - β) * (-z * deriv (fun w => landauPotential H hH q β w) z) = 0 := by
    have hmul : -β * z * deriv (fun w => landauPotential H hH q β w) z =
        β * (-z * deriv (fun w => landauPotential H hH q β w) z) := by ring
    linarith [hrep, heq, hmul]
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · exact hβ1 (by linarith)
  · linarith

/-- **Disproof of literal `\eqref{pivu}` (`main.tex:742, 748`, Erratum #2)**:
on the separable infinite-dimensional Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$ with
$H = \mathrm{diag}(n)$ at $\beta = 2 > 0$ and $z = 1/2 > 0$, the literal `\eqref{pivu}` equation
$N = -z \partial_z \Omega_q$ fails for both $q = 1/2$ and $q = 0$. -/
theorem eq_pivu_paper_false :
    let H := natSeqOp (fun n : ℕ => (n : ℝ))
    let hH := isSelfAdjoint_natSeqOp (fun n : ℕ => (n : ℝ))
    totalNum H hH (1 / 2) 2 (1 / 2) ≠
        -(1 / 2 : ℝ) * deriv (fun w => landauPotential H hH (1 / 2) 2 w) (1 / 2) ∧
      totalNum H hH 0 2 (1 / 2) ≠
        -(1 / 2 : ℝ) * deriv (fun w => landauPotential H hH 0 2 w) (1 / 2) := by
  intro H hH
  have hbd : IsSpectralBddBelow H :=
    isSpectralBddBelow_of_isNonnegative hH natSeqOp_natCast_isNonnegative
  have hcr : H.HasCompactResolvent := natSeqOp_natCast_hasCompactResolvent
  have htc : IsGibbsTraceClass H hH 2 := isGibbsTraceClass_natSeqOp_natCast (by norm_num)
  have hnt : Nontrivial ℓ²(ℕ, ℂ) := nontrivial_l2_nat
  have hv_half : ValidQuonRegion (minSpectrum H) (1 / 2) 2 (1 / 2) := by
    refine ⟨by norm_num, by norm_num, Or.inr ?_⟩
    rw [minSpectrum_natSeqOp_natCast]
    norm_num
  have hv_zero : ValidQuonRegion (minSpectrum H) 0 2 (1 / 2) :=
    ⟨by norm_num, by norm_num, Or.inl le_rfl⟩
  exact ⟨totalNum_ne_neg_z_deriv_landauPotential hH hbd hcr (by norm_num) (by norm_num)
      (by norm_num) hv_half htc,
    totalNum_ne_neg_z_deriv_landauPotential hH hbd hcr (by norm_num) (by norm_num)
      (by norm_num) hv_zero htc⟩

/-- Universal negation of literal `\eqref{pivu}` (`N = -z ∂_z Ω_q`, `main.tex:742, 748`) over
all separable infinite-dimensional complex Hilbert spaces. -/
theorem not_forall_eq_pivu_paper :
    ¬ ∀ (ℋ : Type) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
        [TopologicalSpace.SeparableSpace ℋ] (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H),
        ¬ FiniteDimensional ℂ ℋ → H.IsNonnegative → H.HasCompactResolvent →
          ∀ q ∈ Set.Icc (-1 : ℝ) 1, ∀ β > 0, IsGibbsTraceClass H hH β →
            ∀ z > 0, ValidQuonRegion (minSpectrum H) q β z →
              totalNum H hH q β z =
                -z * deriv (fun w => landauPotential H hH q β w) z := by
  intro hall
  have hsep : TopologicalSpace.SeparableSpace ℓ²(ℕ, ℂ) := separableSpace_l2_nat
  have hv_half : ValidQuonRegion (minSpectrum (natSeqOp (fun n : ℕ => (n : ℝ))))
      (1 / 2) 2 (1 / 2) := by
    refine ⟨by norm_num, by norm_num, Or.inr ?_⟩
    rw [minSpectrum_natSeqOp_natCast]
    norm_num
  exact eq_pivu_paper_false.1
    (hall ℓ²(ℕ, ℂ) (natSeqOp (fun n : ℕ => (n : ℝ))) (isSelfAdjoint_natSeqOp _)
      not_finiteDimensional_l2_nat natSeqOp_natCast_isNonnegative
      natSeqOp_natCast_hasCompactResolvent (1 / 2) ⟨by norm_num, by norm_num⟩ 2 (by norm_num)
      (isGibbsTraceClass_natSeqOp_natCast (by norm_num)) (1 / 2) (by norm_num) hv_half)

end LandauPotential

end Papers.arxiv_2209_05884
