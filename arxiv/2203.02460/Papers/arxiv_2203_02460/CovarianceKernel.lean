module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02460.EulerRate

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Truncated Covariance Kernels, Processes, and Collapsed-Kernel Bounds

Defines the truncated kernels (`thetaPsi1Trunc`, `thetaPsi2Trunc`, `psiCollapseTrunc`) and the
covariance processes `thetaProcess` ($\Theta^n_s$), `thetaProcessGrid`, `thetaHat`
($\widehat{\Theta}^n_s$, with corrected signs vs. `main.tex:650–651`), and `thetaCollapse`
($\Theta^{n,\mathrm{coll}}_s$). Establishes the deterministic $L^2$ scaling, cross-integral
decay, and exact cell expansion for `psiCollapse`, plus `nnvolume`-a.e. agreement between
`thetaProcess` and `thetaProcessGrid`. Uniform $L^2$ reductions (`\eqref{est1}`–`\eqref{est3}` and
convergence to `thetaCollapse`) and uniform $L^4/L^2$ bounds live in `CovarianceReduction`.

## Source correspondence & errata
* `main.tex` (`arXiv:2203.02460v1`), Section 4.3 (`L574–678`):
  `\eqref{theta1}` (`thetaProcess`, `thetaProcessGrid`) and `\eqref{hattheta}` (`thetaHat`,
  `thetaCollapse`).
* Erratum (`main.tex:650–651`, `661–662`): `+ ∫_{η_n(s)}^s ... + ∫_0^{η_n(s)} ...` should
  carry `-` signs for $X^n_{\eta_n(s)} - X^n_s$; `thetaHat` and `thetaCollapse` formalize the
  repaired identity.
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Interval-integral utilities and truncated kernels -/

/-- Transfers `IntervalIntegrable` on `[a, b]` along pointwise equality on `(a, b)`. -/
theorem intervalIntegrable_congr_Ioo_of_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hfg : ∀ u ∈ Ioo a b, f u = g u) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hg).congr_fun
      (fun u hu ↦ (hfg u hu).symm) measurableSet_Ioo)

/-- Rewrites an interval integral on `[a, b]` along pointwise equality on `(a, b)`. -/
theorem intervalIntegral_congr_Ioo_of_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : ∀ s ∈ Ioo a b, f s = g s) : ∫ s in a..b, f s = ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo hfg

/-- Reciprocal-scaling helper: $n^r I \le C \implies I \le C n^{-r}$. -/
theorem le_mul_rpow_neg_of_rpow_mul_le {n : ℕ} (hn : 0 < n) {r I C : ℝ}
    (h : (n : ℝ) ^ r * I ≤ C) : I ≤ C * (n : ℝ) ^ (-r) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hn_pos.le (-r))
  rwa [← mul_assoc, mul_comm ((n : ℝ) ^ (-r)), ← Real.rpow_add hn_pos, add_neg_cancel,
    Real.rpow_zero, one_mul, mul_comm] at h1

/-- Euler grid remainder bound $(s - \eta_n(s))^r \le n^{-r}$ for $r \ge 0$ and $s \ge 0$. -/
theorem rpow_sub_etaGrid_le {n : ℕ} (hn : 0 < n) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (s - etaGrid n s) ^ r ≤ (n : ℝ) ^ (-r) := by
  have h := Real.rpow_le_rpow (self_sub_etaGrid_nonneg hn hs) (self_sub_etaGrid_le_inv hn s) hr
  rwa [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_mul (Nat.cast_nonneg n), neg_one_mul] at h

/-- Uniform power-difference MVT bound when $a, b \ge \delta / 2 > 0$ and $|b - a| \le d$. -/
theorem abs_rpow_sub_rpow_gap_le {α δ a b d : ℝ} (hα : α ≤ 1) (hδ : 0 < δ)
    (ha : δ / 2 ≤ a) (hb : δ / 2 ≤ b) (hd : |b - a| ≤ d) :
    |b ^ α - a ^ α| ≤ |α| * (2 : ℝ) ^ (1 - α) * δ ^ (α - 1) * d := by
  have hpow := Real.rpow_le_rpow_of_nonpos (half_pos hδ) (le_min ha hb) (by linarith : α - 1 ≤ 0)
  rw [Real.div_rpow hδ.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, neg_sub,
    mul_comm] at hpow
  exact ((abs_rpow_sub_rpow_le' hα (lt_of_lt_of_le (half_pos hδ) ha)
    (lt_of_lt_of_le (half_pos hδ) hb)).trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow
      (abs_nonneg _)) hd (abs_nonneg _) (by positivity))).trans_eq (by ring)

/-- Truncated first discrepancy kernel $\mathbf{1}_{u < s} \psi_{n,1}(u, s)$. -/
def thetaPsi1Trunc (n : ℕ) (α s u : ℝ) : ℝ := if u < s then psi1 n α u s else 0

theorem thetaPsi1Trunc_def (n : ℕ) (α s u : ℝ) :
    thetaPsi1Trunc n α s u = if u < s then psi1 n α u s else 0 := by rfl

@[simp] theorem thetaPsi1Trunc_apply (n : ℕ) (α s u : ℝ) :
    thetaPsi1Trunc n α s u = if u < s then psi1 n α u s else 0 := by rfl

theorem measurable_thetaPsi1Trunc (n : ℕ) (α s : ℝ) : Measurable (thetaPsi1Trunc n α s) :=
  (measurable_psi1 n α s).ite measurableSet_Iio measurable_const

theorem intervalIntegrable_thetaPsi1Trunc_sq {n : ℕ} (hn : 0 < n) {α s : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hs : 0 ≤ s) :
    IntervalIntegrable (fun u ↦ thetaPsi1Trunc n α s u ^ 2) volume 0 s :=
  intervalIntegrable_congr_Ioo_of_le hs (intervalIntegrable_psi1_sq hn hα_lo hs)
    fun _ hu ↦ by simp [hu.2]

/-- Truncated second discrepancy kernel $\mathbf{1}_{u < \eta_n(s)} \psi_{n,2}(u, s)$. -/
def thetaPsi2Trunc (n : ℕ) (α s u : ℝ) : ℝ := if u < etaGrid n s then psi2 n α u s else 0

theorem thetaPsi2Trunc_def (n : ℕ) (α s u : ℝ) :
    thetaPsi2Trunc n α s u = if u < etaGrid n s then psi2 n α u s else 0 := by rfl

@[simp] theorem thetaPsi2Trunc_apply (n : ℕ) (α s u : ℝ) :
    thetaPsi2Trunc n α s u = if u < etaGrid n s then psi2 n α u s else 0 := by rfl

theorem measurable_thetaPsi2Trunc (n : ℕ) (α s : ℝ) : Measurable (thetaPsi2Trunc n α s) :=
  (measurable_psi2 n α s).ite measurableSet_Iio measurable_const

/-- Truncated collapsed kernel $\mathbf{1}_{u < s} \psi_{\mathrm{collapse},n}(u, s)$. -/
def psiCollapseTrunc (n : ℕ) (α s u : ℝ) : ℝ := if u < s then psiCollapse n α u s else 0

theorem psiCollapseTrunc_def (n : ℕ) (α s u : ℝ) :
    psiCollapseTrunc n α s u = if u < s then psiCollapse n α u s else 0 := by rfl

@[simp] theorem psiCollapseTrunc_apply (n : ℕ) (α s u : ℝ) :
    psiCollapseTrunc n α s u = if u < s then psiCollapse n α u s else 0 := by rfl

theorem measurable_psiCollapse (n : ℕ) (α s : ℝ) : Measurable (fun u ↦ psiCollapse n α u s) := by
  rw [show (fun u ↦ psiCollapse n α u s) = fun u ↦
      if u < etaGrid n s then (etaGrid n s - etaGrid n u) ^ α - (s - u) ^ α
      else -(s - u) ^ α from funext fun u ↦ psiCollapse_def n α u s]
  exact (((measurable_const.sub (measurable_etaGrid n)).pow_const α).sub
    ((measurable_const.sub measurable_id).pow_const α)).ite measurableSet_Iio
    ((measurable_const.sub measurable_id).pow_const α).neg

theorem measurable_psiCollapseTrunc (n : ℕ) (α s : ℝ) : Measurable (psiCollapseTrunc n α s) :=
  (measurable_psiCollapse n α s).ite measurableSet_Iio measurable_const

/-! ### 2. Covariance processes $\Theta^n$, $\widehat{\Theta}^n$, and $\Theta^{n,\mathrm{coll}}$ -/

section Processes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P) (n : ℕ) (α : ℝ) (σ : ℝ → ℝ)

/-- Auxiliary process $\Theta^n_s$ (`\eqref{theta1}`, `main.tex:575`) evaluated at
`etaLeft n s`. -/
def thetaProcess (X_n X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  σ (X s ω) * hW.itoIntegral (fun u _ ↦ thetaPsi1Trunc n α (s : ℝ) (u : ℝ)) s ω +
    (X_n (etaLeft n s) ω - X_n s ω)

theorem thetaProcess_def (X_n X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    thetaProcess hW n α σ X_n X s ω =
      σ (X s ω) * hW.itoIntegral (fun u _ ↦ thetaPsi1Trunc n α (s : ℝ) (u : ℝ)) s ω +
        (X_n (etaLeft n s) ω - X_n s ω) := by rfl

theorem thetaProcess_apply (X_n X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    thetaProcess hW n α σ X_n X s ω =
      σ (X s ω) * hW.itoIntegral (fun u _ ↦ thetaPsi1Trunc n α (s : ℝ) (u : ℝ)) s ω +
        (X_n (etaLeft n s) ω - X_n s ω) := by rfl

/-- Auxiliary process $\Theta^n_s$ evaluated at the Euler floor grid `etaGrid n (s : ℝ)`. -/
def thetaProcessGrid (X_n X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  σ (X s ω) * hW.itoIntegral (fun u _ ↦ thetaPsi1Trunc n α (s : ℝ) (u : ℝ)) s ω +
    (X_n ⟨etaGrid n (s : ℝ), etaGrid_nonneg n (s : ℝ)⟩ ω - X_n s ω)

theorem thetaProcessGrid_def (X_n X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    thetaProcessGrid hW n α σ X_n X s ω =
      σ (X s ω) * hW.itoIntegral (fun u _ ↦ thetaPsi1Trunc n α (s : ℝ) (u : ℝ)) s ω +
        (X_n ⟨etaGrid n (s : ℝ), etaGrid_nonneg n (s : ℝ)⟩ ω - X_n s ω) := by rfl

theorem thetaProcessGrid_apply (X_n X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    thetaProcessGrid hW n α σ X_n X s ω =
      σ (X s ω) * hW.itoIntegral (fun u _ ↦ thetaPsi1Trunc n α (s : ℝ) (u : ℝ)) s ω +
        (X_n ⟨etaGrid n (s : ℝ), etaGrid_nonneg n (s : ℝ)⟩ ω - X_n s ω) := by rfl

/-- Approximating process $\widehat{\Theta}^n_s$ (`\eqref{hattheta}`, `main.tex:656–663`) with
corrected minus signs for $X^n_{\eta_n(s)} - X^n_s$. -/
def thetaHat (X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  σ (X s ω) * hW.itoIntegral (fun u _ ↦ thetaPsi1Trunc n α (s : ℝ) (u : ℝ)) s ω -
    hW.itoIntegral (fun u ω' ↦
      (if etaGrid n (s : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) < (s : ℝ)
        then ((s : ℝ) - etaGrid n (u : ℝ)) ^ α else 0) * σ (X (etaLeft n u) ω')) s ω -
    hW.itoIntegral (fun u ω' ↦
      thetaPsi2Trunc n α (s : ℝ) (u : ℝ) * σ (X (etaLeft n u) ω'))
      ⟨etaGrid n (s : ℝ), etaGrid_nonneg n (s : ℝ)⟩ ω

theorem thetaHat_def (X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    thetaHat hW n α σ X s ω =
      σ (X s ω) * hW.itoIntegral (fun u _ ↦ thetaPsi1Trunc n α (s : ℝ) (u : ℝ)) s ω -
        hW.itoIntegral (fun u ω' ↦
          (if etaGrid n (s : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) < (s : ℝ)
            then ((s : ℝ) - etaGrid n (u : ℝ)) ^ α else 0) * σ (X (etaLeft n u) ω')) s ω -
        hW.itoIntegral (fun u ω' ↦
          thetaPsi2Trunc n α (s : ℝ) (u : ℝ) * σ (X (etaLeft n u) ω'))
          ⟨etaGrid n (s : ℝ), etaGrid_nonneg n (s : ℝ)⟩ ω := by rfl

theorem thetaHat_apply (X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    thetaHat hW n α σ X s ω =
      σ (X s ω) * hW.itoIntegral (fun u _ ↦ thetaPsi1Trunc n α (s : ℝ) (u : ℝ)) s ω -
        hW.itoIntegral (fun u ω' ↦
          (if etaGrid n (s : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) < (s : ℝ)
            then ((s : ℝ) - etaGrid n (u : ℝ)) ^ α else 0) * σ (X (etaLeft n u) ω')) s ω -
        hW.itoIntegral (fun u ω' ↦
          thetaPsi2Trunc n α (s : ℝ) (u : ℝ) * σ (X (etaLeft n u) ω'))
          ⟨etaGrid n (s : ℝ), etaGrid_nonneg n (s : ℝ)⟩ ω := by rfl

/-- Collapsed single-integral covariance process $\Theta^{n,\mathrm{coll}}_s$. -/
def thetaCollapse (X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  σ (X s ω) * hW.itoIntegral (fun u _ ↦ psiCollapseTrunc n α (s : ℝ) (u : ℝ)) s ω

theorem thetaCollapse_def (X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    thetaCollapse hW n α σ X s ω =
      σ (X s ω) * hW.itoIntegral (fun u _ ↦ psiCollapseTrunc n α (s : ℝ) (u : ℝ)) s ω := by rfl

theorem thetaCollapse_apply (X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    thetaCollapse hW n α σ X s ω =
      σ (X s ω) * hW.itoIntegral (fun u _ ↦ psiCollapseTrunc n α (s : ℝ) (u : ℝ)) s ω := by rfl

end Processes

/-- When `(etaLeft n s : ℝ) = etaGrid n (s : ℝ)`, `thetaProcess` and `thetaProcessGrid` coincide
pointwise on `Ω`. -/
theorem thetaProcess_eq_thetaProcessGrid_of_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (n : ℕ) (α : ℝ) (σ : ℝ → ℝ)
    (X_n X : ℝ≥0 → Ω → ℝ) {s : ℝ≥0} (hs : (etaLeft n s : ℝ) = etaGrid n (s : ℝ)) (ω : Ω) :
    thetaProcess hW n α σ X_n X s ω = thetaProcessGrid hW n α σ X_n X s ω := by
  have hnn : etaLeft n s = ⟨etaGrid n (s : ℝ), etaGrid_nonneg n (s : ℝ)⟩ := NNReal.eq hs
  simp [thetaProcess_def, thetaProcessGrid_def, hnn]

/-- Outside the discrete grid `{k / n}`, `thetaProcess` equals `thetaProcessGrid` pointwise. -/
theorem thetaProcess_eq_thetaProcessGrid_of_ne {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {n : ℕ} (hn : 0 < n) (α : ℝ) (σ : ℝ → ℝ)
    (X_n X : ℝ≥0 → Ω → ℝ) {s : ℝ≥0} (hs : ∀ k : ℕ, (s : ℝ) ≠ (k : ℝ) / n) (ω : Ω) :
    thetaProcess hW n α σ X_n X s ω = thetaProcessGrid hW n α σ X_n X s ω :=
  thetaProcess_eq_thetaProcessGrid_of_eq hW n α σ X_n X (etaLeft_coe_eq_etaGrid hn hs) ω

/-- `thetaProcess` agrees with `thetaProcessGrid` for `nnvolume`-almost every `s : ℝ≥0`. -/
theorem thetaProcess_ae_eq_thetaProcessGrid {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {n : ℕ} (hn : 0 < n) (α : ℝ) (σ : ℝ → ℝ)
    (X_n X : ℝ≥0 → Ω → ℝ) :
    ∀ᵐ s : ℝ≥0 ∂nnvolume, ∀ ω : Ω,
      thetaProcess hW n α σ X_n X s ω = thetaProcessGrid hW n α σ X_n X s ω :=
  (etaLeft_coe_ae_eq_etaGrid hn).mono fun _ hs ω ↦
    thetaProcess_eq_thetaProcessGrid_of_eq hW n α σ X_n X hs ω

/-! ### 3. Deterministic $L^2$ bounds and cell expansion for `psiCollapse` -/

private lemma sq_sub_le_two_sq_add_ck (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

private lemma rpow_two_mul_ck {x : ℝ} (hx : 0 ≤ x) (α : ℝ) : (x ^ α) ^ 2 = x ^ (2 * α) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx, mul_comm α 2]

private lemma rpow_cancel_ck {x : ℝ} (hx : 0 < x) (r : ℝ) : x ^ r * x ^ (-r) = 1 := by
  rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]

theorem intervalIntegrable_psiCollapse_sq {n : ℕ} (hn : 0 < n) {α s : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hs : 0 ≤ s) :
    IntervalIntegrable (fun u ↦ psiCollapse n α u s ^ 2) volume 0 s := by
  have heta_nn := etaGrid_nonneg n s; have heta_le := etaGrid_le hn hs
  refine .trans (b := etaGrid n s) ?_ (intervalIntegrable_congr_Ioo_of_le heta_le
    (TauCeti.intervalIntegrable_sub_rpow (r := 2 * α) (by linarith) (etaGrid n s) s)
    fun _ hu ↦ by rw [psiCollapse_def, ite_eq_right hu.1.not_gt, neg_sq,
      rpow_two_mul_ck (sub_nonneg.mpr hu.2.le)])
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le heta_nn]
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le heta_nn).mp ((((intervalIntegrable_psi1_sq
    hn hα_lo hs).mono_set (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr
      (Or.inl ⟨heta_nn, heta_le⟩)))).const_mul 2).add ((intervalIntegrable_psi2_sq hn α
        hs).const_mul 2))).mono' ((measurable_psiCollapse n α s).pow_const 2).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← psi1_sub_psi2_eq_psiCollapse hu.2]
      exact sq_sub_le_two_sq_add_ck _ _)

theorem intervalIntegrable_psiCollapseTrunc_sq {n : ℕ} (hn : 0 < n) {α s : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hs : 0 ≤ s) :
    IntervalIntegrable (fun u ↦ psiCollapseTrunc n α s u ^ 2) volume 0 s :=
  intervalIntegrable_congr_Ioo_of_le hs (intervalIntegrable_psiCollapse_sq hn hα_lo hs)
    fun _ hu ↦ by simp [hu.2]

/-- Uniform $L^2$ scaling bound $n^{2\alpha + 1} \int_0^s \psi_{\mathrm{collapse},n}(u, s)^2\,du
\le C$ for all $n \ge 1$ and $s \ge 0$. -/
theorem integral_psiCollapse_sq_le {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) :
    ∃ C > 0, ∀ n : ℕ, 0 < n → ∀ s : ℝ, 0 ≤ s →
      (n : ℝ) ^ (2 * α + 1) * ∫ u in (0 : ℝ)..s, psiCollapse n α u s ^ 2 ≤ C := by
  obtain ⟨C₁, _, h_psi1⟩ := lema2_psi1 hα_lo hα_hi; obtain ⟨C₂, _, h_psi2⟩ := lema1_psi2 hα_hi
  have h2α1 : 0 < 2 * α + 1 := by linarith
  refine ⟨2 * C₁ + 2 * C₂ + 1 / (2 * α + 1), by positivity, fun n hn s hs ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heta_nn := etaGrid_nonneg n s; have heta_le := etaGrid_le hn hs
  have h_all := intervalIntegrable_psiCollapse_sq hn hα_lo hs
  have hmem : etaGrid n s ∈ Set.uIcc 0 s := Set.mem_uIcc.mpr (Or.inl ⟨heta_nn, heta_le⟩)
  have h_p1 := h_all.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc hmem)
  have hi1 := (intervalIntegrable_psi1_sq hn hα_lo hs).mono_set
    (uIcc_subset_uIcc Set.left_mem_uIcc hmem)
  have hi2 := intervalIntegrable_psi2_sq hn α hs
  have hmono := (intervalIntegral_mono_Ioo heta_nn h_p1 ((hi1.const_mul 2).add (hi2.const_mul 2))
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
      rw [← psi1_sub_psi2_eq_psiCollapse hu.2]; exact sq_sub_le_two_sq_add_ck _ _)).trans_eq
    (by rw [intervalIntegral.integral_add (hi1.const_mul 2) (hi2.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul])
  rw [← intervalIntegral.integral_add_adjacent_intervals h_p1
    (h_all.mono_set (uIcc_subset_uIcc hmem Set.right_mem_uIcc)), mul_add]
  refine add_le_add (((mul_le_mul_of_nonneg_left (hmono.trans (add_le_add (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval le_rfl heta_nn heta_le (.of_forall fun _ ↦ sq_nonneg _)
      (intervalIntegrable_psi1_sq hn hα_lo hs)) zero_le_two) le_rfl))
    (Real.rpow_nonneg hn_pos.le _)).trans_eq (by ring)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (h_psi1 n hn s hs) zero_le_two)
      (mul_le_mul_of_nonneg_left (h_psi2 n hn s hs) zero_le_two))) ?_
  rw [intervalIntegral_congr_Ioo_of_le heta_le fun _ hu ↦ by
      rw [psiCollapse_def, ite_eq_right hu.1.not_gt, neg_sq,
        rpow_two_mul_ck (sub_nonneg.mpr hu.2.le)],
    TauCeti.integral_sub_rpow (by linarith) (etaGrid n s) s]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (rpow_sub_etaGrid_le hn h2α1.le hs) h2α1.le) (Real.rpow_nonneg hn_pos.le _)).trans_eq
    (by rw [← mul_div_assoc, rpow_cancel_ck hn_pos])

/-- Cross-time decay bound for separated times $s_1 + \delta < s_2 \le T$ when
$2 n^{-1} < \delta$. -/
theorem abs_integral_psiCollapse_mul_le {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    (hα_hi : α < 1 / 2) (T : ℝ) (hT : 0 ≤ T) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ {δ s₁ s₂ : ℝ}, 2 * (n : ℝ)⁻¹ < δ →
      0 ≤ s₁ → s₁ + δ < s₂ → s₂ ≤ T →
      (n : ℝ) ^ (2 * α + 1) *
          |∫ u in (0 : ℝ)..s₁, psiCollapse n α u s₁ * psiCollapse n α u s₂| ≤
        C * δ ^ (α - 1) * (n : ℝ) ^ (α - 1 / 2) := by
  obtain ⟨C_sq, hC_sq, h_sq⟩ := integral_psiCollapse_sq_le hα_lo hα_hi
  refine ⟨Real.sqrt C_sq * Real.sqrt T * |α| * (2 : ℝ) ^ (1 - α) + 1, by positivity,
    fun {n} hn {δ s₁ s₂} hδ hs₁ h12 hs₂ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ_pos : 0 < δ := lt_trans (by positivity) hδ
  let B : ℝ := |α| * (2 : ℝ) ^ (1 - α) * δ ^ (α - 1) * (n : ℝ)⁻¹
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) s₁)
  have hg_int_c : Integrable (fun _ : ℝ ↦ B ^ 2) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs₁).mp intervalIntegrable_const
  have hg_sq_ae : ∀ᵐ u ∂μ, psiCollapse n α u s₂ ^ 2 ≤ B ^ 2 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ (sq_abs _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) (by
        have h_eta₂ := sub_lt_iff_lt_add.mpr (lt_etaGrid_add_inv hn s₂)
        rw [psiCollapse_def, ite_eq_left (by linarith [hu.2, h12] : u < etaGrid n s₂), abs_sub_comm]
        exact abs_rpow_sub_rpow_gap_le (by linarith) hδ_pos
          (by linarith [hu.2, h12, etaGrid_le hn hu.1.le]) (by linarith [hu.2, h12]) (by
            rw [show (s₂ - u) - (etaGrid n s₂ - etaGrid n u) =
              (s₂ - etaGrid n s₂) - (u - etaGrid n u) by ring]
            exact abs_le.mpr ⟨by linarith [self_sub_etaGrid_nonneg hn (by linarith : 0 ≤ s₂),
              self_sub_etaGrid_le_inv hn u],
              by linarith [self_sub_etaGrid_le_inv hn s₂, self_sub_etaGrid_nonneg hn hu.1.le]⟩)) 2)
  have hg_lp : MemLp (fun u ↦ psiCollapse n α u s₂) 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_psiCollapse n α s₂).aestronglyMeasurable).mpr
      (hg_int_c.mono' ((measurable_psiCollapse n α s₂).pow_const 2).aestronglyMeasurable
        (hg_sq_ae.mono fun _ hu ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)]))
  have hprod_le : (∫ u in (0 : ℝ)..s₁, psiCollapse n α u s₁ * psiCollapse n α u s₂) ^ 2 ≤
      C_sq * (n : ℝ) ^ (-(2 * α + 1)) * (T * B ^ 2) := by
    rw [intervalIntegral.integral_of_le hs₁]
    refine (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      ((memLp_two_iff_integrable_sq (measurable_psiCollapse n α s₁).aestronglyMeasurable).mpr
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs₁).mp
          (intervalIntegrable_psiCollapse_sq hn hα_lo hs₁))) hg_lp).trans
      (mul_le_mul (by rw [← intervalIntegral.integral_of_le hs₁]
                      exact le_mul_rpow_neg_of_rpow_mul_le hn (h_sq n hn s₁ hs₁))
        ((integral_mono_ae hg_lp.integrable_sq hg_int_c hg_sq_ae).trans (by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hs₁, sub_zero, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg B)))
        (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
  have habs_le : |∫ u in (0 : ℝ)..s₁, psiCollapse n α u s₁ * psiCollapse n α u s₂| ≤
      Real.sqrt C_sq * Real.sqrt T * B * (n : ℝ) ^ (-(α + 1 / 2)) := by
    rw [← Real.sqrt_sq_eq_abs]; refine (Real.sqrt_le_sqrt hprod_le).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC_sq.le, Real.sqrt_mul hT, Real.sqrt_sq
      (by dsimp only [B]; positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ (-(2 * α + 1))),
      ← Real.rpow_mul hn_pos.le, show -(2 * α + 1) * (1 / 2 : ℝ) = -(α + 1 / 2) by ring]; ring
  have hpow : (n : ℝ) ^ (2 * α + 1) * ((n : ℝ)⁻¹ * (n : ℝ) ^ (-(α + 1 / 2))) =
      (n : ℝ) ^ (α - 1 / 2) := by
    rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
  exact ((mul_le_mul_of_nonneg_left habs_le (Real.rpow_nonneg hn_pos.le _)).trans_eq
    (by dsimp only [B]; rw [← hpow]; ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.rpow_nonneg hδ_pos.le _)) (Real.rpow_nonneg hn_pos.le _))

private lemma mul_integral_etaCell_eq_ck {n : ℕ} (hn : 0 < n) (j : ℕ) (f : ℝ → ℝ) :
    (n : ℝ) * ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n), f ((n : ℝ) * s + -(j : ℝ)) =
      ∫ y in (0 : ℝ)..1, f y := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hsub := intervalIntegral.mul_integral_comp_mul_add (a := (j : ℝ) / n)
    (b := ((j + 1 : ℕ) : ℝ) / n) (f := f) (c := (n : ℝ)) (d := -(j : ℝ))
  rwa [mul_div_cancel₀ _ hn_ne, add_neg_cancel, show (n : ℝ) * (((j + 1 : ℕ) : ℝ) / n) +
    -(j : ℝ) = 1 by rw [mul_div_cancel₀ _ hn_ne]; push_cast; ring] at hsub

/-- Exact cell-by-cell expansion of the normalized `psiCollapse` $L^2$ integral for all $n \ge 1$
and $s \ge 0$, matching `kappa2TrueTerm`. -/
theorem integral_psiCollapse_sq_eq {n : ℕ} (hn : 0 < n) {α s : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hs : 0 ≤ s) :
    let j : ℕ := Nat.floor ((n : ℝ) * s)
    let y : ℝ := (n : ℝ) * s - j
    (n : ℝ) ^ (2 * α + 1) * ∫ u in (0 : ℝ)..s, psiCollapse n α u s ^ 2 =
      y ^ (2 * α + 1) / (2 * α + 1) +
        ∑ k ∈ Finset.range j, ∫ z in (0 : ℝ)..1,
          ((y + ((k + 1 : ℕ) : ℝ) - z) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) ^ 2 := by
  intro j y
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heta : etaGrid n s = (j : ℝ) / n := etaGrid_of_pos hn s
  have hj_le : (j : ℝ) / n ≤ s := by simpa [heta] using etaGrid_le hn hs
  have h_all := intervalIntegrable_psiCollapse_sq hn hα_lo hs
  have hmem : (j : ℝ) / n ∈ Set.uIcc 0 s := Set.mem_uIcc.mpr (Or.inl ⟨by positivity, hj_le⟩)
  have h_p1 := h_all.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc hmem)
  have h_tail : (n : ℝ) ^ (2 * α + 1) * ∫ u in ((j : ℝ) / n)..s, psiCollapse n α u s ^ 2 =
      y ^ (2 * α + 1) / (2 * α + 1) := by
    rw [intervalIntegral_congr_Ioo_of_le hj_le fun _ hu ↦ by
        rw [psiCollapse_def, ite_eq_right (by rw [heta]; exact hu.1.not_gt), neg_sq,
          rpow_two_mul_ck (sub_nonneg.mpr hu.2.le)],
      TauCeti.integral_sub_rpow (by linarith) ((j : ℝ) / n) s, mul_div_assoc',
      ← Real.mul_rpow hn_pos.le (sub_nonneg.mpr hj_le), show (n : ℝ) * (s - (j : ℝ) / n) = y by
        dsimp only [y]; rw [mul_sub, mul_div_cancel₀ _ hn_pos.ne']]
  have h_head : (n : ℝ) ^ (2 * α + 1) * ∫ u in (0 : ℝ)..((j : ℝ) / n), psiCollapse n α u s ^ 2 =
      ∑ k ∈ Finset.range j, ∫ z in (0 : ℝ)..1,
        ((y + ((k + 1 : ℕ) : ℝ) - z) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) ^ 2 := by
    have hsum : ∫ u in (0 : ℝ)..((j : ℝ) / n), psiCollapse n α u s ^ 2 = ∑ i ∈ Finset.range j,
        ∫ u in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), psiCollapse n α u s ^ 2 := by
      simpa only [Nat.cast_zero, zero_div] using (intervalIntegral.sum_integral_adjacent_intervals
        (a := fun i ↦ (i : ℝ) / n) fun i hi ↦ h_p1.mono_set (uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨by positivity, by gcongr⟩)) (Set.mem_uIcc.mpr
            (Or.inl ⟨by positivity, div_le_div_of_nonneg_right (Nat.cast_le.mpr hi)
              hn_pos.le⟩)))).symm
    rw [hsum, Finset.mul_sum, ← Finset.sum_range_reflect (fun k ↦ ∫ z in (0 : ℝ)..1,
      ((y + ((k + 1 : ℕ) : ℝ) - z) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) ^ 2) j]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i < j := Finset.mem_range.mp hi; let k : ℕ := j - 1 - i
    have hj_sub : ((j : ℝ) - (i : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
      rw [← show j - i = k + 1 by omega, Nat.cast_sub hij.le]
    rw [show (n : ℝ) ^ (2 * α + 1) = (n : ℝ) * (n : ℝ) ^ (2 * α) by
        rw [add_comm (2 * α) 1, Real.rpow_add hn_pos, Real.rpow_one],
      mul_assoc, ← intervalIntegral.integral_const_mul, intervalIntegral_congr_Ioo_of_le
      (by gcongr; exact Nat.le_succ i) fun u hu ↦ by
        have hu_lt_j : u < etaGrid n s := by
          rw [heta]
          exact hu.2.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hn_pos.le)
        rw [psiCollapse_def, ite_eq_left hu_lt_j, heta, etaGrid_eq_of_mem_Ico hn hu.1.le hu.2,
          (rpow_two_mul_ck hn_pos.le α).symm, ← mul_pow, mul_sub,
          ← Real.mul_rpow hn_pos.le (sub_nonneg.mpr (by gcongr)),
          ← Real.mul_rpow hn_pos.le (sub_nonneg.mpr ((hu_lt_j.trans_le (etaGrid_le hn hs)).le)),
          show (n : ℝ) * ((j : ℝ) / n - (i : ℝ) / n) = ((k + 1 : ℕ) : ℝ) by
            rw [mul_sub, mul_div_cancel₀ _ hn_pos.ne', mul_div_cancel₀ _ hn_pos.ne', hj_sub],
          show (n : ℝ) * (s - u) = y + ((k + 1 : ℕ) : ℝ) - ((n : ℝ) * u + -(i : ℝ)) by
            have hns : (n : ℝ) * s = (j : ℝ) + y := by dsimp only [y]; ring
            linear_combination hns + hj_sub, sub_sq_comm]]
    exact mul_integral_etaCell_eq_ck hn i fun z ↦
      ((y + ((k + 1 : ℕ) : ℝ) - z) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) ^ 2
  rw [← intervalIntegral.integral_add_adjacent_intervals h_p1 (h_all.mono_set
    (uIcc_subset_uIcc hmem Set.right_mem_uIcc)), mul_add, h_head, h_tail, add_comm]

end

end

end Papers.arxiv_2203_02460
